import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s36053 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 127550328258568) (lf 57349)) (node (lf 3691421747) (lf 1117002666804314179) (lf 1098979475289178150) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 1008900880973955116) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727060930637) (lf 117661971955796) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797121270128132100) (lf 3211601) (lf 1098997064119549960) (lf 9887797121270128132100)) (node (lf 101717040857256) (lf 1117010366271782998) (lf 8560262136579375169606) (lf 101717040857256)) (node (lf 119311441764553) (lf 7896125293534955274286) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986913395) (lf 118757658394632) (lf 7986913395) (lf 7986913395))) (node (node (lf 156134677839884) (lf 3375485) (lf 891803990382395406) (lf 156134677839884)) (node (lf 175926223028284) (lf 9297978755151535980574) (lf 175926223028284) (lf 175926223028284)) (node (lf 17114587351) (lf 12214337590) (lf 17114587351) (lf 17114587351)) (node (lf 140204444672183) (lf 1107970730551590934) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 57727112224777) (lf 1135014320024813612) (lf 7969741119849947774998) (lf 57727112224777)) (node (lf 57729259970569) (lf 11274813480) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 1117015860944044096) (lf 7047274567) (lf 7047274567)) (node (lf 2089087) (lf 1062957274601717828) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597575) (lf 3309863) (lf 1044917583901540360) (lf 1597575)) (node (lf 101716973740197) (lf 963882476215304259) (lf 8781695105466144456742) (lf 101716973740197)) (node (lf 134704738771093) (lf 117659287601196) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104127590605) (lf 138554572243056) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 172037) (lf 3490139) (lf 101166075904012) (lf 172037)) (node (lf 1548443) (lf 1135043456478969976) (lf 1071986461069115472) (lf 1548443)) (node (lf 761931) (lf 9298113871936450363438) (lf 761931) (lf 761931)) (node (lf 112434676557187077582389332) (lf 12349300748) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 352291) (lf 878296495940796446) (lf 1107994367903711246) (lf 352291)) (node (lf 97926681079912863791333380) (lf 112160789856286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 9371864823832450269238) (lf 843877) (lf 843877)) (node (lf 9372058511608756486326) (lf 1130534359360454692) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3154485291) (lf 1080962877555081268) (lf 8707836062781040951318) (lf 3154485291)) (node (lf 1663051) (lf 9371846801737359360040) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 123158724870216) (lf 16577781927) (lf 16577781927)) (node (lf 17114800353) (lf 1130538759688732742) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 972868784883023880) (lf 4630683653)) (node (lf 9002857884217955877012) (lf 15033720928) (lf 129754720993360) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 9298167914032467279916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438291503) (lf 9298276022413756923988) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2080563207) (lf 3228009) (lf 108857020432396) (lf 2080563207)) (node (lf 532541) (lf 6641602572536254922782) (lf 9076897092324469669996) (lf 532541)) (node (lf 1728715) (lf 918833285130879028) (lf 1728715) (lf 1728715)) (node (lf 139104664330421) (lf 138001863180302) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 125906229469349) (lf 1134996726899245086) (lf 6125057704176870785044) (lf 125906229469349)) (node (lf 1630279) (lf 9150539910550412492830) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 13422362688) (lf 1892515) (lf 1892515)) (node (lf 16712130745) (lf 1130533259983028262) (lf 16712130745) (lf 16712130745))) (node (node (lf 11068532865973856059404) (lf 112163272884288) (lf 972878685588357156) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 8265096200508301541416) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751456828358694338600) (lf 9150593976835685220424) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227907) (lf 1130538760896692312) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 972885277557686280) (lf 4765048839)) (node (lf 135802102669479) (lf 963886874261880899) (lf 1099009163311087726) (lf 135802102669479)) (node (lf 53332287348821) (lf 9371765740242601426990) (lf 53332287348821) (lf 53332287348821)) (node (lf 62129722695761) (lf 10401988616) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963857191810515078) (lf 3195253) (lf 738672804676943886) (lf 963857191810515078)) (node (lf 8523358271) (lf 8264925058224903012382) (lf 8523358271) (lf 8523358271)) (node (lf 15101305045) (lf 131953475846196) (lf 15101305045) (lf 15101305045)) (node (lf 66528440148023) (lf 1130531059751780372) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 100617059377319) (lf 878300894926897196) (lf 1098979474081218580) (lf 100617059377319)) (node (lf 1646665) (lf 9297933724652820332584) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 16107044928) (lf 7852564517) (lf 7852564517)) (node (lf 1024123) (lf 129754721116268) (lf 1024123) (lf 1024123))) (node (node (lf 11745452199) (lf 139648916504640) (lf 1071946878650286116) (lf 11745452199)) (node (lf 12396716473473078755400) (lf 95669054717996) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9150666052578913616040) (lf 9150539935839179931724) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178765) (lf 939622408) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548871) (lf 3490079) (lf 101165002031112) (lf 548871)) (node (lf 12282405043) (lf 1135017070347386952) (lf 891803991053746214) (lf 12282405043)) (node (lf 48933972254741) (lf 1144008871808335916) (lf 48933972254741) (lf 48933972254741)) (node (lf 68726792429613) (lf 138552693194836) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1215997189164187654) (lf 3293523) (lf 1071986461069115400) (lf 1215997189164187654)) (node (lf 136351858458792) (lf 1135024762163740739) (lf 8781695123058330501190) (lf 136351858458792)) (node (lf 136903762043081) (lf 9371864819434403758126) (lf 136903762043081) (lf 136903762043081)) (node (lf 16443662515) (lf 129752774836232) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 3473789) (lf 1098969576328445966) (lf 1302559)) (node (lf 565315) (lf 954849988058808350) (lf 565315) (lf 565315)) (node (lf 53332690018385) (lf 1116992771199598646) (lf 53332690018385) (lf 53332690018385)) (node (lf 140204310421719) (lf 138001058660388) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1333122667058069512) (lf 11678277678) (lf 972878684648833046) (lf 1333122667058069512)) (node (lf 57730333745161) (lf 1080956277062369320) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927719) (lf 1135039055815114816) (lf 7449927719) (lf 7449927719)) (node (lf 14093884496544902529086) (lf 1130537660042870852) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335443) (lf 3391789) (lf 101166075904008) (lf 1335443)) (node (lf 103916265447589) (lf 1117004868713644108) (lf 107764488208452) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 138550008840236) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298240007368016167116) (lf 139654889193596) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5704687637) (lf 3408225) (lf 1044925280483049484) (lf 5704687637)) (node (lf 1564827) (lf 6346436652957855711262) (lf 8707908156658962727000) (lf 1564827)) (node (lf 1007711) (lf 9150548926545760272430) (lf 1007711) (lf 1007711)) (node (lf 136905641320661) (lf 118757658394636) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1400995) (lf 89620801388574) (lf 135247849717774) (lf 1400995)) (node (lf 125907840344261) (lf 8855355976573503766558) (lf 125907840344261) (lf 125907840344261)) (node (lf 843843) (lf 131953610063926) (lf 843843) (lf 843843)) (node (lf 66528440295513) (lf 1130538757407031332) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11611234443) (lf 107214598045750) (lf 9076861016248450646038) (lf 11611234443)) (node (lf 15772246155) (lf 8265060171711282511912) (lf 15772246155) (lf 15772246155)) (node (lf 62129454243881) (lf 139651399532616) (lf 62129454243881) (lf 62129454243881)) (node (lf 16980517089) (lf 138004279394384) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 1098969576328445960) (lf 13221798021)) (node (lf 65425170161703) (lf 16107462768) (lf 1044953873154637912) (lf 65425170161703)) (node (lf 119311441649815) (lf 9372026947921477763116) (lf 119311441649815) (lf 119311441649815)) (node (lf 140203773485231) (lf 9150593984532266614870) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838659591) (lf 3195245) (lf 127550328799244) (lf 5838659591)) (node (lf 8389107765) (lf 94568603549726) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 1144013269854847028) (lf 1663131) (lf 1663131)) (node (lf 9298276040563618382004) (lf 698140415546802196) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8412526040113757855906) (lf 918826688060915747) (lf 828753600833699860) (lf 8412526040113757855906)) (node (lf 12027736542807803314182) (lf 9150548917749667250206) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990851) (lf 1144024264971190336) (lf 1990851) (lf 1990851)) (node (lf 16712114409) (lf 1130537658029604902) (lf 16712114409) (lf 16712114409))) (node (node (lf 12684992677) (lf 1597504) (lf 1098979475154960420) (lf 12684992677)) (node (lf 130305886871749) (lf 9371900844932887904296) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789404873) (lf 9372062992111659581512) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 1130534363923857512) (lf 3350935) (lf 3350935)))) (node (node (node (lf 108862792450183) (lf 3162439) (lf 108857020432392) (lf 108862792450183)) (node (lf 135802505322647) (lf 1080980469741125716) (lf 7969885260326791331908) (lf 135802505322647)) (node (lf 6510288983) (lf 963865983540789294) (lf 6510288983) (lf 6510288983)) (node (lf 1657386792527921232) (lf 90170355646472) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7896026205551422750854) (lf 3162487) (lf 1044917583901540366) (lf 7896026205551422750854)) (node (lf 4228243487) (lf 9371729702649489375262) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 8855392017465150701620) (lf 16980353237) (lf 16980353237)) (node (lf 69826975162455) (lf 1130537656821645332) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 127005875364007) (lf 107213926957100) (lf 891794095449096212) (lf 127005875364007)) (node (lf 40136939708425) (lf 9297942731852075089960) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 963886874261880896) (lf 15638241477) (lf 15638241477)) (node (lf 2056435) (lf 134152767889524) (lf 2056435) (lf 2056435))) (node (node (lf 1071961176664260774) (lf 918844288233209928) (lf 8707836070477622345764) (lf 1071961176664260774)) (node (lf 1513271053890756680) (lf 9297969755648862617644) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 15906726091) (lf 8855401037858544992332) (lf 15906726091) (lf 15906726091)) (node (lf 3162383) (lf 107756703023112) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 972858889278226440) (lf 1106053)) (node (lf 16308920467) (lf 13690830883) (lf 972868784883367974) (lf 16308920467)) (node (lf 102762089264516544363790356) (lf 9298059827641410191404) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057873101) (lf 136353804124246) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3422724115) (lf 3359063) (lf 91262015356940) (lf 3422724115)) (node (lf 516147) (lf 1080987068958376032) (lf 1062968266563715152) (lf 516147)) (node (lf 136904298930377) (lf 131953073193006) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007157) (lf 134150821412872) (lf 2007157) (lf 2007157))) (node (node (lf 12819095703) (lf 3383707) (lf 127555697704974) (lf 12819095703)) (node (lf 1614019) (lf 1134993975837982750) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 7896107283534492270646) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140204310323383) (lf 90170356006948) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15637749927) (lf 98966985769012) (lf 8707745990788493377558) (lf 15637749927)) (node (lf 128107668906183) (lf 7527172394363048755240) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927463) (lf 112163608428616) (lf 16040927463) (lf 16040927463)) (node (lf 17114783935) (lf 972886381565771846) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 872488965) (lf 3195187) (lf 972867685371379720) (lf 872488965)) (node (lf 134702591025317) (lf 1144026468625399884) (lf 108863999836230) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 8855392013067104190508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298226494919463764140) (lf 9298122900026426048596) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 116558232961156) (lf 3514795) (lf 891803990382395404) (lf 116558232961156)) (node (lf 2056371) (lf 7527028273677414498334) (lf 9003074076237361938520) (lf 2056371)) (node (lf 1810643) (lf 9371954891426951331886) (lf 1810643) (lf 1810643)) (node (lf 134706483601589) (lf 138004547862540) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 55528894341157) (lf 10603749406) (lf 1071984262045827086) (lf 55528894341157)) (node (lf 125908377247941) (lf 116558836432926) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 8265096208204882935862) (lf 1892581) (lf 1892581)) (node (lf 1693419988264484952) (lf 891803996086911014) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 15771984011) (lf 1080963977066709046) (lf 747687703466000420) (lf 15771984011)) (node (lf 44535388921869) (lf 9371864816135868874792) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731139051561) (lf 9150539933640156676168) (lf 57731139051561) (lf 57731139051561)) (node (lf 139654890193120) (lf 138005084799056) (lf 139654890193120) (lf 139654890193120)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 118759604551688) (lf 1543577607)) (node (lf 11437512780695877238806) (lf 16643981379) (lf 1108004267937939544) (lf 11437512780695877238806)) (node (lf 135804116066455) (lf 98967723868206) (lf 135804116066455) (lf 135804116066455)) (node (lf 1080995317913796782) (lf 9298276023513268551766) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615985488019) (lf 3244399) (lf 1071975465952673804) (lf 100615985488019)) (node (lf 12685058221) (lf 9297933719155262193694) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 7822338320538517733428) (lf 6510321741) (lf 6510321741)) (node (lf 2023543) (lf 101165002874900) (lf 2023543) (lf 2023543))) (node (node (lf 1368103) (lf 13087604776) (lf 8781397857995132813332) (lf 1368103)) (node (lf 118210990497927) (lf 9298239963929923944478) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 1008918473160097856) (lf 7315726437) (lf 7315726437)) (node (lf 136905641238713) (lf 138001864130628) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1062952877763674276) (lf 117658683621440) (lf 891802891542118436) (lf 1062952877763674276)) (node (lf 129756131049668) (lf 9150593959243499175976) (lf 129756131049668) (lf 129756131049668)) (node (lf 136904835899561) (lf 123158993305676) (lf 136904835899561) (lf 136904835899561)) (node (lf 3514795) (lf 1130534364192292972) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205152082650513412) (lf 3293511) (lf 1098987168514752520) (lf 9740205152082650513412)) (node (lf 9076653869361651925142) (lf 1135023665269669972) (lf 1062957271447371844) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 1135002771931004974) (lf 6510288981) (lf 6510288981)) (node (lf 16175194345) (lf 12349300744) (lf 16175194345) (lf 16175194345))) (node (node (lf 5972860937) (lf 3342711) (lf 882795691481792526) (lf 5972860937)) (node (lf 12819292319) (lf 7822230222052832739358) (lf 12819292319) (lf 12819292319)) (node (lf 6510338135) (lf 9298122882434240004148) (lf 6510338135) (lf 6510338135)) (node (lf 113039213253971786519593046) (lf 138001058545686) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 8486322024707362447522) (lf 954857689941966892) (lf 8781695095570539806740) (lf 8486322024707362447522)) (node (lf 57730333745223) (lf 9150395800859894513704) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 1135023662652096576) (lf 15906676901) (lf 15906676901)) (node (lf 14020088513050675347516) (lf 891820488761327684) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1433769) (lf 13423370312) (lf 9076861023945032040484) (lf 1433769)) (node (lf 7718232147) (lf 7896026213243641315372) (lf 7718232147) (lf 7718232147)) (node (lf 9224444023324234301610) (lf 8855446073854818779212) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424537) (lf 127550328242184) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 747680004065902600) (lf 1597573)) (node (lf 64324987297813) (lf 954875276826345507) (lf 1098969576328790054) (lf 64324987297813)) (node (lf 134704470319301) (lf 7896125292435443646508) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057823949) (lf 136354475212896) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161207443) (lf 3539287) (lf 738671705165299724) (lf 14161207443)) (node (lf 11585104751533025017898) (lf 1117024659922944112) (lf 1062977062656868432) (lf 11585104751533025017898)) (node (lf 1117015867454570696) (lf 7896161322331974303790) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727597867061) (lf 85222083428364) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1835166) (lf 3506559) (lf 108857020432398) (lf 1835166)) (node (lf 1613893) (lf 7896107270340352737310) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 7896125297933001785398) (lf 15101305049) (lf 15101305049)) (node (lf 9372063017957968363702) (lf 1130531060825522212) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 128105521160357) (lf 12080144436) (lf 1044917583902015510) (lf 128105521160357)) (node (lf 127556839325892) (lf 8265042157312772997160) (lf 127556839325892) (lf 127556839325892)) (node (lf 16577847527) (lf 9298077857433082495048) (lf 16577847527) (lf 16577847527)) (node (lf 17114833145) (lf 1062958374113345606) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 101166210138120) (lf 1409392645)) (node (lf 6936804533563976614036) (lf 14362001443) (lf 1071965575314260038) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 9150548925446248644652) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856929839) (lf 9371954912317672259668) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 116560313360516) (lf 3260771) (lf 12348686348) (lf 116560313360516)) (node (lf 9224227824150015983770) (lf 8855193846986918133790) (lf 9003074085033454960744) (lf 9224227824150015983770)) (node (lf 1827027) (lf 9372080992216517935150) (lf 1827027) (lf 1827027)) (node (lf 136905641205941) (lf 90170355646478) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88255274414891845003001860) (lf 963859941058854942) (lf 6124994653782087483412) (lf 88255274414891845003001860)) (node (lf 7822338331541218279556) (lf 136350046027806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 9150593966940080570422) (lf 1876131) (lf 1876131)) (node (lf 136905775554777) (lf 1130522264866586662) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 59926403964941) (lf 109964249595968) (lf 8781397866791225835556) (lf 59926403964941)) (node (lf 59928820162629) (lf 131952670539816) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500509225) (lf 9150548940839411433544) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162371) (lf 1062968269717995608) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 134152767569928) (lf 2617368583)) (node (lf 101717107957911) (lf 16913031292) (lf 1108013064030961768) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 100067235512366) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1974385) (lf 9372063014101892137072) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532423) (lf 3408241) (lf 747678904554258446) (lf 118208171532423)) (node (lf 1564735) (lf 7527055295275178770462) (lf 1564735) (lf 1564735)) (node (lf 761941) (lf 9371864822732938641460) (lf 761941) (lf 761941)) (node (lf 69827109511271) (lf 85222083919892) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 88858040197222780681601030) (lf 1116999921246863400) (lf 972878684514615316) (lf 88858040197222780681601030)) (node (lf 963880284776317062) (lf 9372080983420424912926) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852630117) (lf 1144026463994478656) (lf 7852630117) (lf 7852630117)) (node (lf 16711884985) (lf 138003206307928) (lf 16711884985) (lf 16711884985))) (node (node (lf 61026049810447) (lf 131954482479168) (lf 9002902910864219226148) (lf 61026049810447)) (node (lf 53331750395977) (lf 9372026945722454507560) (lf 53331750395977) (lf 53331750395977)) (node (lf 9150666052579048063144) (lf 139651667968076) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227913) (lf 1099009161364930670) (lf 3227913) (lf 3227913)))) (node (node (node (lf 3020005387) (lf 3391821) (lf 134148203872264) (lf 3020005387)) (node (lf 101717107974313) (lf 1008923977362178134) (lf 8781623064364780814404) (lf 101717107974313)) (node (lf 8120967257) (lf 9298059828740921819182) (lf 8120967257) (lf 8120967257)) (node (lf 16175177961) (lf 108862053597192) (lf 16175177961) (lf 16175177961))) (node (node (lf 153937533632520) (lf 3449251) (lf 1044925280483049486) (lf 153937533632520)) (node (lf 17114325151) (lf 9371756724247253647390) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 9371954894725486215220) (lf 6376054815) (lf 6376054815)) (node (lf 136905775538391) (lf 1062934734277804054) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1384489) (lf 1008913530458210348) (lf 7305649325995941199894) (lf 1384489)) (node (lf 57729796874309) (lf 7822239234749645635624) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 1117010363385823296) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 16980549869) (lf 972885282054144068) (lf 16980549869) (lf 16980549869))) (node (node (lf 1974445) (lf 963880277192015939) (lf 972878685722574886) (lf 1974445)) (node (lf 14295916691) (lf 918828887084367916) (lf 14295916691) (lf 14295916691)) (node (lf 62129722712109) (lf 9372026965513663807564) (lf 62129722712109) (lf 62129722712109)) (node (lf 3391773) (lf 107756703039496) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 130849265795080) (lf 90117)) (node (lf 3557187603) (lf 1117002671837872200) (lf 1107986674543935526) (lf 3557187603)) (node (lf 1744981) (lf 1080958476085624876) (lf 1744981) (lf 1744981)) (node (lf 68727060930605) (lf 123159530176596) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 25840603750411) (lf 3244369) (lf 1062977062656868360) (lf 25840603750411)) (node (lf 136351858475188) (lf 1117010363385823299) (lf 8707836089169320017990) (lf 136351858475188)) (node (lf 136903762043093) (lf 8265060175009817395246) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986896947) (lf 138003205521416) (lf 7986896947) (lf 7986896947))) (node (node (lf 156136825323532) (lf 3391869) (lf 91264834125838) (lf 156136825323532)) (node (lf 175926223028284) (lf 9371765731446508404766) (lf 175926223028284) (lf 175926223028284)) (node (lf 14967038111) (lf 963870381587300406) (lf 14967038111) (lf 14967038111)) (node (lf 136905775440087) (lf 747687708499165220) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1333088032240467976) (lf 1144008874291871788) (lf 8560036930209727168534) (lf 1333088032240467976)) (node (lf 57730333810761) (lf 954855485616947240) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274535) (lf 1135030259721961536) (lf 7047274535) (lf 7047274535)) (node (lf 69826975227999) (lf 1130533261996294212) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1204363) (lf 3326247) (lf 1062931982679457800) (lf 1204363)) (node (lf 101716973740181) (lf 1008918477656555596) (lf 9076861025044543668262) (lf 101716973740181)) (node (lf 134705007206597) (lf 123156845821996) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104127590573) (lf 139654083887216) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 434197) (lf 3539291) (lf 882795691481792524) (lf 434197)) (node (lf 2056381) (lf 1144050655733727352) (lf 1099008059235991632) (lf 2056381)) (node (lf 1007709) (lf 9371900848231422787630) (lf 1007709) (lf 1007709)) (node (lf 112434676557187077582389300) (lf 16845832204) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 417827) (lf 783715955963707422) (lf 118753162035214) (lf 417827)) (node (lf 97926681115941660810297348) (lf 7822338308443889827870) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 116560447045686) (lf 942181) (lf 942181)) (node (lf 2039929) (lf 1098968479434702884) (lf 2039929) (lf 2039929))) (node (node (lf 7181017131) (lf 1116991674574110772) (lf 8707908120375079010326) (lf 7181017131)) (node (lf 12175328511995280900106) (lf 112161460944936) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15503777959) (lf 131954818023496) (lf 15503777959) (lf 15503777959)) (node (lf 17114734817) (lf 118757658394704) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 1044926379994693640) (lf 4630814725)) (node (lf 9002857885867424645268) (lf 15033172035) (lf 130854232637520) (lf 9002857885867424645268)) (node (lf 103367511432038939215052822) (lf 9371954890327439704108) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13503521126143666995246) (lf 9372062998708729348180) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3691241495) (lf 3260777) (lf 1044943972181000204) (lf 3691241495)) (node (lf 8389140541) (lf 774706001621647390) (lf 9076897093423981297774) (lf 8389140541)) (node (lf 2056403) (lf 12080119860) (lf 2056403) (lf 2056403)) (node (lf 134705544077493) (lf 138004279394318) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99517413499013) (lf 1144003926154002462) (lf 828752501322055700) (lf 99517413499013)) (node (lf 56630687899719) (lf 9298113863140357341214) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990891) (lf 963880277192015936) (lf 1990891) (lf 1990891)) (node (lf 136905775456473) (lf 1071947981182058534) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11611234469) (lf 524323) (lf 1044936279626416164) (lf 11611234469)) (node (lf 100344827939109294114947140) (lf 8855392010868080934952) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205487591464) (lf 9298167929425630068808) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3293443) (lf 1062977065811017832) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 1044942872669356040) (lf 11208417415)) (node (lf 135802102669463) (lf 963886881576763476) (lf 1108016362565845102) (lf 135802102669463)) (node (lf 66526426882133) (lf 918829986595995694) (lf 66526426882133) (lf 66526426882133)) (node (lf 1657386792662171752) (lf 16844439560) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 963870386419851410) (lf 3228021) (lf 891795194289242126) (lf 963870386419851410)) (node (lf 4228309039) (lf 8855220868584682405918) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 136351522422836) (lf 15101305037) (lf 15101305037)) (node (lf 69826975260759) (lf 1062934734143586324) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 100616656707719) (lf 819749701120606252) (lf 1107986673335975956) (lf 100616656707719)) (node (lf 44535120453701) (lf 783718698434543656) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 16643981376) (lf 6778560549) (lf 6778560549)) (node (lf 1040507) (lf 138004548485228) (lf 1040507) (lf 1040507))) (node (node (lf 16040452267) (lf 139646432993344) (lf 1098968476817162276) (lf 16040452267)) (node (lf 1513262256791060552) (lf 9297942734051098345516) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1925227) (lf 9298113888429124780108) (lf 1925227) (lf 1925227)) (node (lf 3195149) (lf 81365202731016) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3522847) (lf 882786895388639240) (lf 155659)) (node (lf 12148170899) (lf 1144024267454660680) (lf 8560181054193896308774) (lf 12148170899)) (node (lf 64327403610133) (lf 109962706092076) (lf 64327403610133) (lf 64327403610133)) (node (lf 68726792233005) (lf 139652204838996) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1215997190170861574) (lf 3391829) (lf 1108015258624950280) (lf 1215997190170861574)) (node (lf 516157) (lf 1144031964036055126) (lf 9003056051943247773766) (lf 516157)) (node (lf 123709622493385) (lf 116559910174766) (lf 123709622493385) (lf 123709622493385)) (node (lf 16577880275) (lf 138004547862536) (lf 16577880275) (lf 16577880275))) (node (node (lf 1288063580368977934) (lf 3506557) (lf 1107976775717404686) (lf 1288063580368977934)) (node (lf 581699) (lf 1008893184392560670) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 1135007169977516086) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310421687) (lf 882795697320525860) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11342766245) (lf 11677491246) (lf 1062950677196406806) (lf 11342766245)) (node (lf 99135754527527676485877828) (lf 1116985074618204200) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986798663) (lf 1144046255204073536) (lf 7986798663) (lf 7986798663)) (node (lf 14093884496544902398014) (lf 1130538759554515012) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597587) (lf 3457325) (lf 882795691481792520) (lf 1597587)) (node (lf 103916265447573) (lf 1117004870861127756) (lf 972885284000301124) (lf 103916265447573)) (node (lf 8117540287063797563540) (lf 139649520484396) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298240007368016167084) (lf 8265105231896812109908) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136283283) (lf 3440993) (lf 1062939679260966924) (lf 117110136283283)) (node (lf 2056383) (lf 6420223629252828135454) (lf 8781695132953935151192) (lf 2056383)) (node (lf 680011) (lf 9298122879135705120814) (lf 680011) (lf 680011)) (node (lf 136905641320629) (lf 138003205521420) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1466531) (lf 900806791725080606) (lf 1044953867785797646) (lf 1466531)) (node (lf 112713432342661) (lf 9150503881753393463326) (lf 112713432342661) (lf 112713432342661)) (node (lf 876611) (lf 136351656640566) (lf 876611) (lf 876611)) (node (lf 66528306077785) (lf 101166211096614) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15772000427) (lf 12215148598) (lf 828753601907441700) (lf 15772000427)) (node (lf 1053954476615417994) (lf 8855355982071061905448) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 66528037642341) (lf 7896161336625625464904) (lf 66528037642341) (lf 66528037642341)) (node (lf 16712081633) (lf 129752774836304) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 107763146588293) (lf 3522875) (lf 107764488110088) (lf 107763146588293)) (node (lf 65424633159703) (lf 16107044931) (lf 1062968271664152664) (lf 65424633159703)) (node (lf 135804250415255) (lf 9372062976718496792620) (lf 135804250415255) (lf 135804250415255)) (node (lf 140203773452463) (lf 9150666042126304673878) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838921751) (lf 3244397) (lf 130849266335756) (lf 5838921751)) (node (lf 499757) (lf 7895981169550786134046) (lf 499757) (lf 499757)) (node (lf 9224371956932425629850) (lf 109963242962996) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9150688575524852891828) (lf 738675560972320788) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8412490009117514285188) (lf 918841537642201128) (lf 7231871355800711905300) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 9298122870339612098590) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 13690830912) (lf 1990819) (lf 1990819)) (node (lf 16712114393) (lf 1107976778201088038) (lf 16712114393) (lf 16712114393))) (node (node (lf 15906218149) (lf 116559171977280) (lf 1107986674409717796) (lf 15906218149)) (node (lf 130306960629957) (lf 8265105207707556298792) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835915977) (lf 9372081006510169096264) (lf 136904835915977) (lf 136904835915977)) (node (lf 3416479) (lf 1130537662458789992) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2751537159) (lf 3211591) (lf 972886377069330440) (lf 2751537159)) (node (lf 135801968320663) (lf 1080980471888609364) (lf 8560181070686570725444) (lf 135801968320663)) (node (lf 66526426882121) (lf 1008901980485582894) (lf 66526426882121) (lf 66526426882121)) (node (lf 132507192107241) (lf 137999715434504) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1543675913) (lf 3252619) (lf 1071939182068416526) (lf 1543675913)) (node (lf 8523341871) (lf 810734798640676894) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 9150539922645040398388) (lf 16980353229) (lf 16980353229)) (node (lf 69826975162423) (lf 1130538756333289492) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 127005338427527) (lf 918841537910636588) (lf 972858889278717972) (lf 127005338427527)) (node (lf 48933703852103) (lf 7379508369780556333096) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 1008922871206674496) (lf 15638241445) (lf 15638241445)) (node (lf 2056427) (lf 138005085356148) (lf 2056427) (lf 2056427))) (node (node (lf 11745468585) (lf 13422362659) (lf 8781623046772594769956) (lf 11745468585)) (node (lf 12396716473473078755400) (lf 9371756731943835041836) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 15906726059) (lf 9150548943038434689100) (lf 15906726059) (lf 15906726059)) (node (lf 3211535) (lf 108856348868616) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1044916484389896200) (lf 1138821)) (node (lf 8929043885775664726162) (lf 13691543628) (lf 1044926379995037734) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 9371846803936382615596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104127639757) (lf 138552827412566) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10134659219) (lf 3408215) (lf 108856348885004) (lf 10134659219)) (node (lf 516139) (lf 1117015865977405536) (lf 1071975465952673872) (lf 516139)) (node (lf 1008925627905638600) (lf 136351119769646) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 68727597867123) (lf 138005084798984) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14966579351) (lf 3408255) (lf 891820483057057806) (lf 14966579351)) (node (lf 1630403) (lf 1144001175226941470) (lf 1630403) (lf 1630403)) (node (lf 1585320401323098192) (lf 8265042165009354391606) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140204310192311) (lf 137999715794980) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 128105521160359) (lf 98960543318068) (lf 7969885235038023893014) (lf 128105521160359)) (node (lf 128107668906181) (lf 109962437656616) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 7896125307828606435400) (lf 16577798375) (lf 16577798375)) (node (lf 17114718431) (lf 1130522267014070342) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1409359877) (lf 3277107) (lf 1044925280483049480) (lf 1409359877)) (node (lf 134702591025301) (lf 14228414548) (lf 972886383511928902) (lf 134702591025301)) (node (lf 9003002018649834291348) (lf 9298113870836938735660) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9298240007367613317292) (lf 9371909876321398472788) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 116560313360530) (lf 3539297) (lf 91264834125836) (lf 116560313360530)) (node (lf 1400987) (lf 92369580261406) (lf 9076861052532334362712) (lf 1400987)) (node (lf 1810635) (lf 9298239972726016966702) (lf 1810635) (lf 1810635)) (node (lf 139104933028053) (lf 138004682096652) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88253503491431971867082756) (lf 13087522846) (lf 1108013059601661966) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 117658348077086) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 8855392018564662329398) (lf 1925349) (lf 1925349)) (node (lf 1693419988130267224) (lf 1130512369261789222) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 8633859947400709554314) (lf 1116992774085738550) (lf 7969741127546529169444) (lf 8633859947400709554314)) (node (lf 59928551710789) (lf 116559507521576) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642313) (lf 9298113886230101524552) (lf 66528037642313) (lf 66528037642313)) (node (lf 139654890127584) (lf 138005219033168) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 127555697704968) (lf 2617319431)) (node (lf 11437512784544503480342) (lf 16644595832) (lf 1062977067757174888) (lf 11437512784544503480342)) (node (lf 9076798002144061571270) (lf 8264952088618760306734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144046262788374702) (lf 9372081014206750490710) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 118208171532435) (lf 3285391) (lf 1071984262045827084) (lf 118208171532435)) (node (lf 16980091061) (lf 9371720695450234617886) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 7896125296833490157620) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511283) (lf 138001058529300) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 30239724216359) (lf 954870334661230632) (lf 882806691967041556) (lf 30239724216359)) (node (lf 127007083520135) (lf 9372026940224896368670) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852597349) (lf 1080976068271767616) (lf 7852597349) (lf 7852597349)) (node (lf 136905641107641) (lf 138001998348358) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1433647) (lf 117653516083264) (lf 7969885242734605287460) (lf 1433647)) (node (lf 129757137707210) (lf 9298167911833444024360) (lf 129757137707210) (lf 129757137707210)) (node (lf 136905372803273) (lf 131955086458956) (lf 136905372803273) (lf 136905372803273)) (node (lf 3547567) (lf 1130537662727225452) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006739467) (lf 3342663) (lf 118753162035208) (lf 1006739467)) (node (lf 9076626847213796245654) (lf 1135023662652096579) (lf 1098986069003206724) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 1144009971319963694) (lf 5973385289) (lf 5973385289)) (node (lf 16175194345) (lf 16845832200) (lf 16175194345) (lf 16175194345))) (node (node (lf 153933104447496) (lf 3375481) (lf 891802890870751246) (lf 153933104447496)) (node (lf 17114325175) (lf 8855247890182446678046) (lf 17114325175) (lf 17114325175)) (node (lf 8523620447) (lf 9371909858729212428340) (lf 8523620447) (lf 8523620447)) (node (lf 113039213253971786519593014) (lf 882790749182656534) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 8486285992611741450374) (lf 954870334929666092) (lf 9076861015148939018260) (lf 8486285992611741450374)) (node (lf 48933166964745) (lf 9371756729744811786280) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 1144030862041055296) (lf 16443547845) (lf 16443547845)) (node (lf 14020088513050675216444) (lf 1130512371275055172) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1974447) (lf 954873077803057187) (lf 882806693175001126) (lf 1974447)) (node (lf 102158438002440724053245970) (lf 8855256905078282829868) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1941613) (lf 9150593979034708475980) (lf 1941613) (lf 1941613)) (node (lf 3473689) (lf 90162369511432) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 101165136265224) (lf 1138823)) (node (lf 11363464594523139899412) (lf 954875284275494988) (lf 8560262118987189125158) (lf 11363464594523139899412)) (node (lf 117112149942421) (lf 9150503889449974857772) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104396091597) (lf 138553498501216) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7748434236364146507923) (lf 3277145) (lf 972858889278226444) (lf 7748434236364146507923)) (node (lf 1564861) (lf 1135039058432458864) (lf 1071984262045827152) (lf 1564861)) (node (lf 1117015867454554312) (lf 8265096203806836424750) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 66528305913909) (lf 137998641561612) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1335331) (lf 1335363) (lf 972886377069330446) (lf 1335331)) (node (lf 46734412161093) (lf 8855337962174994251806) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305049) (lf 8265060179407863906358) (lf 15101305049) (lf 15101305049)) (node (lf 9372063017957968232630) (lf 1062939682415673380) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 15637881001) (lf 954862087988478004) (lf 1062931982679932950) (lf 15637881001)) (node (lf 1044953874296258756) (lf 8855337967672552390696) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040911047) (lf 9371864833728054919240) (lf 16040911047) (lf 16040911047)) (node (lf 17114833137) (lf 1130533262130511942) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 882796790993436680) (lf 2483134469)) (node (lf 9002857885867424759972) (lf 14362632278) (lf 1098987173078532166) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 9298122878036193493036) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826572574823) (lf 9150666041026793046100) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1237015) (lf 3309923) (lf 127555697704972) (lf 1237015)) (node (lf 1548349) (lf 9150341752166807830558) (lf 9076861061328427384936) (lf 1548349)) (node (lf 1827019) (lf 100067638165556) (lf 1827019) (lf 1827019)) (node (lf 136905641074869) (lf 137999849668622) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 88255274414894044026257412) (lf 1080953531370700830) (lf 828744804740546580) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 138549069316126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 9371954895824997842998) (lf 1925351) (lf 1925351)) (node (lf 136905775554745) (lf 1044926383417786406) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 59926403915789) (lf 112155286831139) (lf 882806693040783396) (lf 59926403915789)) (node (lf 44535388872717) (lf 136350717116456) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487820872) (lf 9298122893429356281928) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3187075) (lf 1130533263338471512) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 135252279214088) (lf 4764852231)) (node (lf 105015777091751) (lf 17046986878) (lf 1071986466035187820) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 7822239238048180518958) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 62129856946281) (lf 9372081028500401651824) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782210711) (lf 3457393) (lf 101165002031118) (lf 118209782210711)) (node (lf 4362592311) (lf 95668115193886) (lf 4362592311) (lf 4362592311)) (node (lf 8389369933) (lf 116560312827956) (lf 8389369933) (lf 8389369933)) (node (lf 69827109511255) (lf 137998642053140) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 88859811084653856798556166) (lf 1134999476013858856) (lf 1044936278552674324) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 6420241649148895789096) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693637) (lf 14227767360) (lf 7315693637) (lf 7315693637)) (node (lf 136904835801273) (lf 127555698122856) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 61026049777679) (lf 138549404860480) (lf 972867685371740196) (lf 61026049777679)) (node (lf 62127843418185) (lf 9298275998224501112872) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855486620552901755048) (lf 7896161338824648720460) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260681) (lf 1130537662861443182) (lf 3260681) (lf 3260681)))) (node (node (node (lf 3020005381) (lf 3457357) (lf 1044953867785797640) (lf 3020005381)) (node (lf 136901614297269) (lf 1080981569252753494) (lf 9076861041537218084932) (lf 136901614297269)) (node (lf 8120901705) (lf 9371846805035894243374) (lf 8120901705) (lf 8120901705)) (node (lf 1974509) (lf 138001997414408) (lf 1974509) (lf 1974509))) (node (node (lf 1302683) (lf 3539321) (lf 1071946878649925646) (lf 1302683)) (node (lf 1144019320927797406) (lf 7379517371482252951582) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8523603999) (lf 9150666023434607001652) (lf 8523603999) (lf 8523603999)) (node (lf 136905775538359) (lf 1130533258909286422) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 22542605918217) (lf 1080971124496269356) (lf 738672807629848598) (lf 22542605918217)) (node (lf 44535120437257) (lf 8264961092519480180776) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1135024762163740736) (lf 1892455) (lf 1892455)) (node (lf 16980549853) (lf 1130522266879852612) (lf 16980549853) (lf 16980549853))) (node (node (lf 1974441) (lf 963880284506996808) (lf 1044936279760633894) (lf 1974441)) (node (lf 16309215443) (lf 11543248940) (lf 16309215443) (lf 16309215443)) (node (lf 68726792478797) (lf 9298276018015710412876) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440925) (lf 108856348885000) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 286725) (lf 3408159) (lf 738671705165299720) (lf 286725)) (node (lf 7717953587) (lf 1135017068199903304) (lf 8560172046994641551398) (lf 7717953587)) (node (lf 64327135158293) (lf 1116987273641459756) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129722466349) (lf 131955623329876) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961448981879698046982) (lf 3260753) (lf 1071984262045827080) (lf 9961448981879698046982)) (node (lf 1116994424628740264) (lf 1117010368419266646) (lf 8781623065464292442182) (lf 1116994424628740264)) (node (lf 123709622509769) (lf 9150503890549486485550) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577896691) (lf 127553751547912) (lf 16577896691) (lf 16577896691))) (node (node (lf 156136825651220) (lf 3416479) (lf 1044926379994693646) (lf 156136825651220)) (node (lf 21475369022) (lf 918821190502973470) (lf 21475369022) (lf 21475369022)) (node (lf 17114587295) (lf 1008906378532094006) (lf 17114587295) (lf 17114587295)) (node (lf 136905775440055) (lf 1130494776941264932) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1333122667058085924) (lf 1144021519279570988) (lf 8707610882799672016918) (lf 1333122667058085924)) (node (lf 48933703852041) (lf 963862685005905960) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986864231) (lf 1144037459110920256) (lf 7986864231) (lf 7986864231)) (node (lf 69826975227967) (lf 1071964473856475204) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1335435) (lf 3424553) (lf 1098960780235292680) (lf 1335435)) (node (lf 99517816152213) (lf 1008918479804039244) (lf 9076870032243798425638) (lf 99517816152213)) (node (lf 121510330671253) (lf 131952938975276) (lf 121510330671253) (lf 121510330671253)) (node (lf 130307497500845) (lf 138555109113976) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 696341) (lf 3318163) (lf 891802890870751244) (lf 696341)) (node (lf 1564851) (lf 1144052854756982908) (lf 1108015258624950352) (lf 1564851)) (node (lf 778323) (lf 8265105211006091182126) (lf 778323) (lf 778323)) (node (lf 112434528969722038816768052) (lf 138001863180300) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1351843) (lf 810737553727979550) (lf 127550328799246) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 7896125284738862252062) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827459) (lf 117659958689846) (lf 827459) (lf 827459)) (node (lf 66528440393833) (lf 1130537657895387172) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7181033515) (lf 1135006073083625524) (lf 8781713111068560949270) (lf 7181033515)) (node (lf 15772262603) (lf 7822338313941447966760) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 136352864600136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 16980582641) (lf 138003205521488) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 11074183301) (lf 3440955) (lf 1062940778772611080) (lf 11074183301)) (node (lf 1499191) (lf 15033983072) (lf 134152767570000) (lf 1499191)) (node (lf 119311441748119) (lf 9150666019036560490540) (lf 119311441748119) (lf 119311441748119)) (node (lf 13503584176538450182190) (lf 9372081013107238862932) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 5838725143) (lf 3309929) (lf 1071965570347876364) (lf 5838725143)) (node (lf 4094074925) (lf 7379472335485979164702) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 1008905279020466228) (lf 1728667) (lf 1728667)) (node (lf 9298276040563618513108) (lf 129752774836238) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 125906229502117) (lf 1144001175226966046) (lf 7231862348601457147924) (lf 125906229502117)) (node (lf 12027736550504451858498) (lf 9371900839435329765406) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925315) (lf 1008916274136809536) (lf 1925315) (lf 1925315)) (node (lf 136905775456441) (lf 1130534359494672422) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15906218155) (lf 1335360) (lf 1062950678135930916) (lf 15906218155)) (node (lf 100344237589254090412032012) (lf 9150539916047970631720) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751488355205353373736) (lf 9150666034429723279432) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3318163) (lf 1130533264412213352) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 1062957271447273480) (lf 13355901063)) (node (lf 100617327796375) (lf 1008922871206674467) (lf 1108019661100728436) (lf 100617327796375)) (node (lf 5973401685) (lf 11677466670) (lf 5973401685) (lf 5973401685)) (node (lf 1657386792662171728) (lf 85222083428360) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 963870385950048390) (lf 3277173) (lf 82468740972558) (lf 963870385950048390)) (node (lf 4228309023) (lf 9150368773764572102686) (lf 4228309023) (lf 4228309023)) (node (lf 16980386013) (lf 138550545711156) (lf 16980386013) (lf 16980386013)) (node (lf 69826975260727) (lf 1130533258775068692) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 127005875314855) (lf 94562295316515) (lf 7305793440084505690132) (lf 127005875314855)) (node (lf 48933166964805) (lf 7379481348182792060968) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 16912449600) (lf 15906709733) (lf 15906709733)) (node (lf 2072827) (lf 130854233006190) (lf 2072827) (lf 2072827))) (node (node (lf 12819226791) (lf 139651063988288) (lf 1107975676206120996) (lf 12819226791)) (node (lf 1513271052884082760) (lf 810742495222071340) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 7449976939) (lf 9371900864724097204300) (lf 7449976939) (lf 7449976939)) (node (lf 3244301) (lf 90162369495048) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548875) (lf 3178789) (lf 891794094777597960) (lf 548875)) (node (lf 16308936883) (lf 1144024264971190339) (lf 8781541983078813581350) (lf 16308936883)) (node (lf 64327135043605) (lf 7896107278036934131756) (lf 64327135043605) (lf 64327135043605)) (node (lf 110016824881924623630630956) (lf 123159664394326) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1204243) (lf 3424597) (lf 1108019656671526920) (lf 1204243)) (node (lf 499763) (lf 1144031961552699459) (lf 9076861042636729712710) (lf 499763)) (node (lf 136904298930389) (lf 117659421818926) (lf 136904298930389) (lf 136904298930389)) (node (lf 16309182643) (lf 130852286480392) (lf 16309182643) (lf 16309182643))) (node (node (lf 1288081174635470870) (lf 3539325) (lf 12348686350) (lf 1288081174635470870)) (node (lf 614467) (lf 1080950779504230430) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 1144014369366474806) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 135805995245751) (lf 891802896575283236) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 128104447402149) (lf 1144009973803499566) (lf 1071957876451164182) (lf 128104447402149)) (node (lf 119310502125765) (lf 1134999473396121640) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798631) (lf 1144050653250650176) (lf 7986798631) (lf 7986798631)) (node (lf 14093884496544365527102) (lf 108862053679174) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 891802890870751240) (lf 7158066364012550996100)) (node (lf 134702859493557) (lf 1135019269370642508) (lf 1062957276547874884) (lf 134702859493557)) (node (lf 9003002018649834406036) (lf 7896161321232462676012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8855504637150434525356) (lf 8855401042256591503444) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136283269) (lf 3473761) (lf 1071946878649925644) (lf 117110136283269)) (node (lf 1466539) (lf 6641584558137745408030) (lf 9003056061838852423768) (lf 1466539)) (node (lf 12765696389844770111562) (lf 9150593962542034059310) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104664576213) (lf 138004279394316) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1351717) (lf 918841536971112478) (lf 1071975465952673806) (lf 1351717)) (node (lf 125908377215173) (lf 9298077834343338311710) (lf 125908377215173) (lf 125908377215173)) (node (lf 942147) (lf 138550679928886) (lf 942147) (lf 942147)) (node (lf 1693419988264583272) (lf 138001058676774) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11745452171) (lf 12214362166) (lf 7231871364596804927524) (lf 11745452171)) (node (lf 1679437) (lf 9150503887250951602216) (lf 1679437) (lf 1679437)) (node (lf 62129454227529) (lf 8265096218100487585864) (lf 62129454227529) (lf 62129454227529)) (node (lf 1144052860462170336) (lf 138004547862608) (lf 1144052860462170336) (lf 1144052860462170336)))) (node (node (node (lf 1105927) (lf 3350935) (lf 108863999754248) (lf 1105927)) (node (lf 11437260579116744491030) (lf 16107724912) (lf 1071975470918910040) (lf 11437260579116744491030)) (node (lf 118211661586583) (lf 9372080991117006307372) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144046262788374758) (lf 9298239994716249522262) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 30238650327059) (lf 3309933) (lf 1044953867785797644) (lf 30238650327059)) (node (lf 8389107757) (lf 8855211861385427648542) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 9150485879449511854132) (lf 1810525) (lf 1810525)) (node (lf 9298262528114529304756) (lf 747682760227078164) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8412526037914533249156) (lf 11274616867) (lf 7969741118750436147220) (lf 8412526037914533249156)) (node (lf 12027736550504384708614) (lf 9371909846634584522782) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8929278100447367282850) (lf 954875276826345536) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 16712114361) (lf 1130538757541249062) (lf 16712114361) (lf 16712114361))) (node (node (lf 15906349229) (lf 116553870237760) (lf 882795692287361060) (lf 15906349229)) (node (lf 1062970472097464516) (lf 9371909852132142661672) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136904835915945) (lf 116561923440716) (lf 136904835915945) (lf 136904835915945)) (node (lf 3449251) (lf 1130538761970434152) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2751537157) (lf 3227975) (lf 1044943972181000200) (lf 2751537157)) (node (lf 7010591510958326464662) (lf 1117009266760155220) (lf 972885277557784644) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 1080959575597252654) (lf 5973401673) (lf 5973401673)) (node (lf 16175194349) (lf 91269867290632) (lf 16175194349) (lf 16175194349))) (node (node (lf 5972877333) (lf 3277175) (lf 747687700647411726) (lf 5972877333)) (node (lf 8523341855) (lf 7527082316872943042590) (lf 8523341855) (lf 8523341855)) (node (lf 1135030266232471756) (lf 8265105214304626065460) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 69826975031351) (lf 738675561106538518) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 127005875298439) (lf 11544059948) (lf 8560262109091584475156) (lf 127005875298439)) (node (lf 57729796874311) (lf 7527082322370501181480) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 1080980466318344256) (lf 16443613413) (lf 16443613413)) (node (lf 2072701) (lf 135252279517302) (lf 2072701) (lf 2072701))) (node (node (lf 1433773) (lf 13423108168) (lf 8707908128071660404772) (lf 1433773)) (node (lf 1728595) (lf 819749694476828716) (lf 1728595) (lf 1728595)) (node (lf 16040943819) (lf 9298122895628379537484) (lf 16040943819) (lf 16040943819)) (node (lf 3244303) (lf 5368807432) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1071938082556772360) (lf 1204357)) (node (lf 1482805) (lf 13690830915) (lf 1062940778772955174) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 112161729380396) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104127639725) (lf 139652339056726) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013707411) (lf 3424599) (lf 5368823820) (lf 12013707411)) (node (lf 1007679) (lf 1135030262339436640) (lf 1098997064119550032) (lf 1007679)) (node (lf 1117015867454570708) (lf 138550143057966) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 68727597867109) (lf 135250333057032) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 999903581552459926) (lf 3441023) (lf 107757508788238) (lf 999903581552459926)) (node (lf 1663171) (lf 109961766567966) (lf 1663171) (lf 1663171)) (node (lf 15101321433) (lf 9150485880549023481910) (lf 15101321433) (lf 15101321433)) (node (lf 135805189939383) (lf 972867689868099620) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12416524453) (lf 918841538447507508) (lf 8560181045397803286550) (lf 12416524453)) (node (lf 1044953874296258756) (lf 7822320299542938452008) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638257863) (lf 8265060189303468556360) (lf 15638257863) (lf 15638257863)) (node (lf 17114718399) (lf 1044943975603830854) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 1062939679260966920) (lf 2483101701)) (node (lf 103915996881045) (lf 14227767363) (lf 1044943977549987910) (lf 103915996881045)) (node (lf 1761367) (lf 9371900847131911159852) (lf 1761367) (lf 1761367)) (node (lf 1957999) (lf 9150593983432754987092) (lf 1957999) (lf 1957999))) (node (node (lf 954862087049461892) (lf 3162467) (lf 1044926379994693644) (lf 954862087049461892)) (node (lf 2056363) (lf 7822176178857304195102) (lf 9003083083436616695896) (lf 2056363)) (node (lf 2056413) (lf 9298276001523035996206) (lf 2056413) (lf 2056413)) (node (lf 139104933028021) (lf 138005084798988) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88255274414894044227608610) (lf 954852741804097566) (lf 1108015258624950286) (lf 88255274414894044227608610)) (node (lf 125907840311429) (lf 123155906297886) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990885) (lf 9371900852629469298742) (lf 1990885) (lf 1990885)) (node (lf 16712130805) (lf 137999850012710) (lf 16712130805) (lf 16712130805))) (node (node (lf 1417261) (lf 1135007172595253302) (lf 8560036937906308562980) (lf 1417261)) (node (lf 42336231399437) (lf 117659019165736) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642281) (lf 8265105225299742343240) (lf 66528037642281) (lf 66528037642281)) (node (lf 139654621692128) (lf 1044953871208480856) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 129754720993288) (lf 4764803079)) (node (lf 93696104730988573316399126) (lf 16912769148) (lf 1071984267011932264) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 9371756733043346669614) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144046262788341934) (lf 9150666047623862812768) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 118209782145171) (lf 3342703) (lf 1108015258624950284) (lf 118209782145171)) (node (lf 16980091053) (lf 6641611579735509680158) (lf 16980091053) (lf 16980091053)) (node (lf 794717) (lf 8265060178308352278580) (lf 794717) (lf 794717)) (node (lf 66528440377431) (lf 882790749048438804) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 30239724199943) (lf 1008913530189774888) (lf 891813891221798932) (lf 30239724199943)) (node (lf 127008023044231) (lf 9298275992726942973982) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258181) (lf 1117004865827602496) (lf 7047258181) (lf 7047258181)) (node (lf 16712016089) (lf 16845832272) (lf 16712016089) (lf 16712016089))) (node (node (lf 25841409253391) (lf 117660831105088) (lf 8560181053094384680996) (lf 25841409253391)) (node (lf 1062970472097464516) (lf 9371954888128416448552) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136904835670185) (lf 136353133035596) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178761) (lf 1108015261108060268) (lf 3178761) (lf 3178761)))) (node (node (node (lf 5033287691) (lf 3424585) (lf 127550328799240) (lf 5033287691)) (node (lf 9076653869361651826838) (lf 1144030864524427348) (lf 8560262135479863541828) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 109962840309806) (lf 8120901717) (lf 8120901717)) (node (lf 1974511) (lf 107762541953032) (lf 1974511) (lf 1974511))) (node (node (lf 153937533648916) (lf 3408249) (lf 90165322481678) (lf 153937533648916)) (node (lf 12819226783) (lf 9150395795362336374814) (lf 12819226783) (lf 12819226783)) (node (lf 6510338079) (lf 8855446060660679245876) (lf 6510338079) (lf 6510338079)) (node (lf 113038991888536552793096246) (lf 972862741730230294) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8486322021408760414342) (lf 963864889196724268) (lf 6125057705276382412822) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 819747495453573160) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 1008923970718318656) (lf 16443547813) (lf 16443547813)) (node (lf 14020088513050138345532) (lf 107762542051396) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1417385) (lf 954873077803057219) (lf 891813892429758502) (lf 1417385)) (node (lf 14430150867) (lf 9297978762848117375020) (lf 14430150867) (lf 14430150867)) (node (lf 68727060930667) (lf 9371954907919625748556) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490073) (lf 91262015356936) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 82468740972552) (lf 1204359)) (node (lf 11363716799950764785700) (lf 963882476215304227) (lf 8781623047872106397734) (lf 11363716799950764785700)) (node (lf 134704738771141) (lf 9371864818334892130348) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104396091565) (lf 139653010145376) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1220629) (lf 3359067) (lf 972859988789870604) (lf 1220629)) (node (lf 1548467) (lf 1135039060579942512) (lf 1099005860212703312) (lf 1548467)) (node (lf 778333) (lf 8855392014166615818286) (lf 778333) (lf 778333)) (node (lf 68727329300533) (lf 90170355646476) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 303139) (lf 136350381572163) (lf 1044943972181000206) (lf 303139)) (node (lf 97926681115943860034904130) (lf 9298059819944828796958) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843421) (lf 8855355989767643299894) (lf 1843421) (lf 1843421)) (node (lf 9150697582724241866934) (lf 1130533259848810532) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1044936279962468516) (lf 963869282075574307) (lf 1098960780235767830) (lf 1044936279962468516)) (node (lf 127557845983430) (lf 9150485872852442087464) (lf 127557845983430) (lf 127557845983430)) (node (lf 16040911015) (lf 116561655005256) (lf 16040911015) (lf 16040911015)) (node (lf 17114833121) (lf 1130534361642156102) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 891803990382395400) (lf 4630618117)) (node (lf 9002857885867424759956) (lf 14362001475) (lf 118759604551760) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 9371909854331165917228) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826572574767) (lf 9298239993616737894484) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2080563219) (lf 3178857) (lf 129754720993292) (lf 2080563219)) (node (lf 4362575925) (lf 9297915704756752678942) (lf 9076870068527682142312) (lf 4362575925)) (node (lf 2056415) (lf 8264961099116549947444) (lf 2056415) (lf 2056415)) (node (lf 139104664461525) (lf 12349300750) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99517413531813) (lf 1080971123556745246) (lf 675621313334919188) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 139648580960286) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 9372062982216054931510) (lf 1990887) (lf 1990887)) (node (lf 16712130793) (lf 1130531060959739942) (lf 16712130793) (lf 16712130793))) (node (node (lf 11068316684945203691532) (lf 112161125400640) (lf 891813892295540772) (lf 11068316684945203691532)) (node (lf 59928820162573) (lf 138549740404776) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205487820840) (lf 9371909869724328706120) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195139) (lf 1071975468972752984) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 891820483057057800) (lf 2617434119)) (node (lf 105015777091735) (lf 17046683715) (lf 1099008063799459948) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 7896026214343152943150) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129856946257) (lf 10401972232) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782145159) (lf 3482023) (lf 972858889278226446) (lf 118209782145159)) (node (lf 4362592303) (lf 7822203200455068467230) (lf 4362592303) (lf 4362592303)) (node (lf 761933) (lf 117659824472116) (lf 761933) (lf 761933)) (node (lf 69827109511223) (lf 972862741596012564) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 88859811120682653817520134) (lf 1135014319756378152) (lf 1062950677062189076) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 774711499179786280) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693605) (lf 14362001472) (lf 7315693605) (lf 7315693605)) (node (lf 9187586568371679461560) (lf 138004280049768) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11142328850567594852390) (lf 138546787147840) (lf 1044925280483409956) (lf 11142328850567594852390)) (node (lf 62128917192781) (lf 9372062974519473537064) (lf 62128917192781) (lf 62128917192781)) (node (lf 9150634525732254580904) (lf 8265096220299510841420) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293449) (lf 1108016360619688046) (lf 3293449) (lf 3293449)))) (node (node (node (lf 5167489029) (lf 3490125) (lf 1062968266563715080) (lf 5167489029)) (node (lf 136901614297257) (lf 1080981565829988419) (lf 972886377069412422) (lf 136901614297257)) (node (lf 103972048137830297584173128) (lf 112161863598126) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1974505) (lf 10402529288) (lf 1974505) (lf 1974505))) (node (node (lf 1269907) (lf 3187075) (lf 1098968476816801806) (lf 1269907)) (node (lf 175926223028284) (lf 7527091324072197799966) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101321431) (lf 9372080995515052818484) (lf 15101321431) (lf 15101321431)) (node (lf 140204444672231) (lf 1071941933532561430) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 57727112241189) (lf 1116987276527599660) (lf 8560027923010472411158) (lf 57727112241189)) (node (lf 57730333745221) (lf 900812289283194920) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 1144031961552699456) (lf 7449944167) (lf 7449944167)) (node (lf 16980484317) (lf 1044942876092203076) (lf 16980484317) (lf 16980484317))) (node (node (lf 131953073684648) (lf 1080973872671359048) (lf 1062950678270148646) (lf 131953073684648)) (node (lf 14430134419) (lf 954857684640202796) (lf 14430134419) (lf 14430134419)) (node (lf 68726792478765) (lf 9372062994310682837068) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473693) (lf 5368823816) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90119) (lf 3440927) (lf 747678904554258440) (lf 90119)) (node (lf 92487031301390908245950482) (lf 1135017065582231619) (lf 9002893904764476096550) (lf 92487031301390908245950482)) (node (lf 64327403610181) (lf 1135001672419377196) (lf 64327403610181) (lf 64327403610181)) (node (lf 68726792429645) (lf 136353669906516) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1215988393071165446) (lf 3293521) (lf 1099005860212703240) (lf 1215988393071165446)) (node (lf 136351858475176) (lf 1135024764781297750) (lf 8707908146763358076998) (lf 136351858475176)) (node (lf 136904298930391) (lf 9298077843139431333934) (lf 136904298930391) (lf 136904298930391)) (node (lf 16443662547) (lf 138004279394312) (lf 16443662547) (lf 16443662547))) (node (node (lf 156136825651212) (lf 3441021) (lf 1071947978161569806) (lf 156136825651212)) (node (lf 21475369020) (lf 10603724830) (lf 21475369020) (lf 21475369020)) (node (lf 1843297) (lf 1080963973643763766) (lf 1843297) (lf 1843297)) (node (lf 136905775308983) (lf 101166076878884) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1333122667058085896) (lf 107214061174830) (lf 101165136740374) (lf 1333122667058085896)) (node (lf 57729796874249) (lf 1008898681950699560) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927751) (lf 1117024657037197376) (lf 7449927751) (lf 7449927751)) (node (lf 14093884496544902529118) (lf 1130534361507938372) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597579) (lf 3457321) (lf 747687700647411720) (lf 1597579)) (node (lf 134702322573477) (lf 1080976073842098252) (lf 9076897053841562697766) (lf 134702322573477)) (node (lf 134704470204565) (lf 136350985551916) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104127393965) (lf 139654620758136) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704687637) (lf 3375457) (lf 90165322481676) (lf 5704687637)) (node (lf 1564843) (lf 1144052852273938499) (lf 1108019656671526992) (lf 1564843)) (node (lf 778315) (lf 8855401021365870575662) (lf 778315) (lf 778315)) (node (lf 112434676543674628493180980) (lf 16844980236) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1368227) (lf 819744752982736926) (lf 129749620490254) (lf 1368227)) (node (lf 117111747322053) (lf 8265060166213724373022) (lf 117111747322053) (lf 117111747322053)) (node (lf 827427) (lf 123157516910646) (lf 827427) (lf 827427)) (node (lf 66528440393817) (lf 1107975678689460260) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11745468587) (lf 1144013272338382900) (lf 9003074039953478221846) (lf 11745468587)) (node (lf 13758980235) (lf 7896125290236420390952) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 138551887888456) (lf 1908841) (lf 1908841)) (node (lf 16980582625) (lf 127553751547984) (lf 16980582625) (lf 16980582625)))) (node (node (node (lf 13221666949) (lf 3473723) (lf 1071947978161569800) (lf 13221666949)) (node (lf 65424633258023) (lf 16107044899) (lf 135252279214160) (lf 65424633258023)) (node (lf 135804250415303) (lf 9298239971626505338924) (lf 135804250415303) (lf 135804250415303)) (node (lf 140203907735783) (lf 8855446079352376918102) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3691175943) (lf 3342697) (lf 118753162035212) (lf 3691175943)) (node (lf 499765) (lf 7527046288075924013086) (lf 499765) (lf 499765)) (node (lf 2056395) (lf 1080962874132135988) (lf 2056395) (lf 2056395)) (node (lf 9298276040563618513076) (lf 138004682096654) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6641602578041397330052) (lf 900827139132686376) (lf 738671708118220820) (lf 6641602578041397330052)) (node (lf 12027664485213765386246) (lf 8855401012569777553438) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925283) (lf 1117002666804314176) (lf 1925283) (lf 1925283)) (node (lf 136905775325369) (lf 1098969578946330662) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 130303739125925) (lf 548928) (lf 1071957877390688292) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 9298113868637915480104) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803303) (lf 9298239987019668127816) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326211) (lf 1071984265065775208) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 1098986069003108360) (lf 13356032135)) (node (lf 105015642742935) (lf 1008922877850550356) (lf 891820483728162884) (lf 105015642742935)) (node (lf 66526963769431) (lf 954858784151830574) (lf 66526963769431) (lf 66526963769431)) (node (lf 1657386792662138960) (lf 85222217662472) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 963870386419851398) (lf 3309941) (lf 972859988789870606) (lf 963870386419851398)) (node (lf 8523341879) (lf 9297942726354516951070) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 139650057355316) (lf 14832804045) (lf 14832804045)) (node (lf 65428660084791) (lf 1071941933398343700) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 100617059360903) (lf 94568939257900) (lf 882786896194338836) (lf 100617059360903)) (node (lf 57729259987013) (lf 95668786282536) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 17046683712) (lf 16443580645) (lf 16443580645)) (node (lf 2089211) (lf 138004682702958) (lf 2089211) (lf 2089211))) (node (node (lf 16040452263) (lf 918844280247222307) (lf 8560262117887677497380) (lf 16040452263)) (node (lf 1513271053890756684) (lf 98967589650476) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16040960235) (lf 8265105227498765598796) (lf 16040960235) (lf 16040960235)) (node (lf 3293453) (lf 91262015340552) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 81369229328392) (lf 77978150488493595035746308)) (node (lf 16308953267) (lf 1144024269602144328) (lf 9002902911963730853926) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 8855337969871575646252) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 110016382146554406048989228) (lf 131955757547606) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1543675923) (lf 3539285) (lf 90162369511436) (lf 1543675923)) (node (lf 1007677) (lf 1080987066810892384) (lf 1044953867785797712) (lf 1007677)) (node (lf 136903762026697) (lf 123156980039726) (lf 136903762026697) (lf 136903762026697)) (node (lf 9224480056519836713138) (lf 138004682096648) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1288081174635470862) (lf 3359103) (lf 118759604551694) (lf 1288081174635470862)) (node (lf 680003) (lf 1116979577060065310) (lf 680003) (lf 680003)) (node (lf 1585320401457348688) (lf 109963377180726) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204310323415) (lf 1130512369127571492) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12416524455) (lf 1144021519413788718) (lf 7969876227838769135638) (lf 12416524455)) (node (lf 128106595147973) (lf 1144006672785080360) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1144052852273938496) (lf 6912794663) (lf 6912794663)) (node (lf 17114783983) (lf 138001997496390) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1089541) (lf 3457327) (lf 90165322481672) (lf 1089541)) (node (lf 101716973625493) (lf 1144026466477916236) (lf 1071964475802632260) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 8265096202707324796972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298240007368015970476) (lf 9150548947436481200212) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 98966046916740) (lf 3490145) (lf 101166210138124) (lf 98966046916740)) (node (lf 1466523) (lf 756691603112132638) (lf 8781713147352444665944) (lf 1466523)) (node (lf 1827037) (lf 9298167915131978907694) (lf 1827037) (lf 1827037)) (node (lf 139104664576181) (lf 129752774836236) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29140078370853) (lf 10940039198) (lf 1108004263508508686) (lf 29140078370853)) (node (lf 117111478853765) (lf 9371864810638310735902) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 139650191573046) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1693419988264583256) (lf 1130511269750145062) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 15772016811) (lf 963870386754863158) (lf 7305658340891777351716) (lf 15772016811)) (node (lf 44535388921925) (lf 9298077839840896450600) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500738633) (lf 8855392028460266979400) (lf 66527500738633) (lf 66527500738633)) (node (lf 139654890193136) (lf 138004682096720) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 12348686344) (lf 1006706695)) (node (lf 11437512784544503578646) (lf 16644333688) (lf 1098997068683182168) (lf 11437512784544503578646)) (node (lf 122609976533143) (lf 810743594733699118) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372026984762366017710) (lf 9372026971011221946454) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47832447049751) (lf 3162479) (lf 1062968266563715084) (lf 47832447049751)) (node (lf 1024061) (lf 9150359766565317345310) (lf 1024061) (lf 1024061)) (node (lf 6510321749) (lf 112162266251316) (lf 6510321749) (lf 6510321749)) (node (lf 9298276040562678857908) (lf 101165472841748) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8412526040113556504708) (lf 11275624488) (lf 8560036929110215540756) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 9150666011339979096094) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 963882476215304256) (lf 1876069) (lf 1876069)) (node (lf 136905641238745) (lf 107764488822852) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 130304812884133) (lf 116561319460928) (lf 9002893903664964468772) (lf 130304812884133)) (node (lf 120960038027460) (lf 8855446054063609479208) (lf 120960038027460) (lf 120960038027460)) (node (lf 136904835899593) (lf 117661435084876) (lf 136904835899593) (lf 136904835899593)) (node (lf 3482023) (lf 1071986464089030764) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899282953) (lf 3260743) (lf 1071965570347876360) (lf 4899282953)) (node (lf 9076653869361651925158) (lf 1117009268907638868) (lf 1044942872669454404) (lf 9076653869361651925158)) (node (lf 8120901719) (lf 1116988373153087534) (lf 8120901719) (lf 8120901719)) (node (lf 16175194349) (lf 137999849668616) (lf 16175194349) (lf 16175194349))) (node (node (lf 5972877321) (lf 3309943) (lf 101166075904014) (lf 5972877321)) (node (lf 12819292335) (lf 98966650126366) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 8855401024664405458996) (lf 1826911) (lf 1826911)) (node (lf 65427854778423) (lf 101165472858134) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 6715398561535624495238) (lf 13087637548) (lf 8707908119275567382548) (lf 6715398561535624495238)) (node (lf 44535120453641) (lf 8264952085320225423400) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 1117009263874179136) (lf 15906676933) (lf 15906676933)) (node (lf 68727329366077) (lf 138005219573878) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 16174669997) (lf 13422362691) (lf 8781695104366632828964) (lf 16174669997)) (node (lf 5839167571) (lf 100067101294636) (lf 5839167571) (lf 5839167571)) (node (lf 16040943787) (lf 9371909871923351961676) (lf 16040943787) (lf 16040943787)) (node (lf 3408153) (lf 118753161478152) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 1107966880112607240) (lf 1335429)) (node (lf 64324987412517) (lf 13691805772) (lf 1071947978161913894) (lf 64324987412517)) (node (lf 119311307530437) (lf 7822338316140471222316) (lf 119311307530437) (lf 119311307530437)) (node (lf 130307900154029) (lf 131956428636256) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161191059) (lf 3490135) (lf 127550328258572) (lf 14161191059)) (node (lf 417835) (lf 1144037461594194016) (lf 1108004263508508752) (lf 417835)) (node (lf 1117012018962530504) (lf 139649654702126) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 68727597867093) (lf 138005219033096) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1843359) (lf 3473791) (lf 1044942872669356046) (lf 1843359)) (node (lf 1728707) (lf 7822320294045380313118) (lf 1728707) (lf 1728707)) (node (lf 1843423) (lf 112162400469046) (lf 1843423) (lf 1843423)) (node (lf 9372063017957968363734) (lf 1044925283906158628) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 15637749925) (lf 12080930868) (lf 972859988790345750) (lf 15637749925)) (node (lf 118760746303684) (lf 7896107275837910876200) (lf 118760746303684) (lf 118760746303684)) (node (lf 15638257831) (lf 8855355999663247949896) (lf 15638257831) (lf 15638257831)) (node (lf 9408965512754617893054) (lf 1130531063107223622) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 1071946878649925640) (lf 4630585349)) (node (lf 134702322458773) (lf 14228676692) (lf 1062958376059502662) (lf 134702322458773)) (node (lf 65426915254343) (lf 8855401020266358947884) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826572574827) (lf 9298167936022699835476) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 954862087049461892) (lf 3195235) (lf 107764488110092) (lf 954862087049461892)) (node (lf 2056347) (lf 7895963155152276619294) (lf 9076870059731589120088) (lf 2056347)) (node (lf 1810587) (lf 9372062977818008420398) (lf 1810587) (lf 1810587)) (node (lf 136905641205973) (lf 85222083428366) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88255274378863047984037892) (lf 954870333990141982) (lf 1108016358136594446) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 131951999451166) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 8855401025763917086774) (lf 1876163) (lf 1876163)) (node (lf 136905775554793) (lf 972868789379727398) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 24741897609229) (lf 1144014371850010678) (lf 8707610890496253411364) (lf 24741897609229)) (node (lf 59928551710733) (lf 123156577386536) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129453998121) (lf 8855401035659521736776) (lf 62129453998121) (lf 62129453998121)) (node (lf 138555110064352) (lf 1130531064315183192) (lf 138555110064352) (lf 138555110064352)))) (node (node (node (lf 1543626759) (lf 3506497) (lf 130854232637448) (lf 1543626759)) (node (lf 101717107957927) (lf 16912449603) (lf 1099005864776204392) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 819750793988456494) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144045712696983726) (lf 9298240000213807661152) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615985488007) (lf 3375473) (lf 738671705165299726) (lf 100615985488007)) (node (lf 138551150149804) (lf 783713200876404766) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389369941) (lf 9150503893848021368884) (lf 8389369941) (lf 8389369941)) (node (lf 66528440377399) (lf 891797948303196180) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 56628540203047) (lf 1080971124227833896) (lf 101165002522644) (lf 56628540203047)) (node (lf 1035945575462789314) (lf 9372062969021915398174) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258149) (lf 1135019264605519936) (lf 7047258149) (lf 7047258149)) (node (lf 16712016057) (lf 118759605100632) (lf 16712016057) (lf 16712016057))) (node (node (lf 61026049810471) (lf 131948912074816) (lf 8781541981979301953572) (lf 61026049810471)) (node (lf 129757137707204) (lf 9150666016837537234984) (lf 129757137707204) (lf 129757137707204)) (node (lf 9150666052579048063176) (lf 138552156323916) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211529) (lf 1130538762238869612) (lf 3211529) (lf 3211529)))) (node (node (node (lf 111062084173963) (lf 3293515) (lf 130849266335752) (lf 111062084173963)) (node (lf 9076653868811560468630) (lf 1144030866671910996) (lf 8707836088069808390212) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 7896107279136445759534) (lf 6510288969) (lf 6510288969)) (node (lf 16175177961) (lf 138001863180296) (lf 16175177961) (lf 16175177961))) (node (node (lf 153937533648904) (lf 3424633) (lf 972867685371379726) (lf 153937533648904)) (node (lf 17114325167) (lf 9297969747952281223198) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 9150593965840568942644) (lf 8523604055) (lf 8523604055)) (node (lf 140204444672243) (lf 1044920335768289302) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8486322024707295297670) (lf 1008900885470511148) (lf 828752501456273430) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 7379517376979811090472) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 1080981565829988416) (lf 15369543845) (lf 15369543845)) (node (lf 114852565098911132447113276) (lf 138001863278660) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 16174653609) (lf 963880277192015907) (lf 101166210482214) (lf 16174653609)) (node (lf 16309199059) (lf 9371765739143089799212) (lf 16309199059) (lf 16309199059)) (node (lf 62129722712141) (lf 9150666036628746534988) (lf 62129722712141) (lf 62129722712141)) (node (lf 3375389) (lf 12348145672) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 972859988789870600) (lf 1335431)) (node (lf 11363716799950764785684) (lf 963882481382768716) (lf 8707908129171172032550) (lf 11363716799950764785684)) (node (lf 119311307415701) (lf 116559775957036) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057627309) (lf 136355548954736) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 172051) (lf 3391835) (lf 747687700647411724) (lf 172051)) (node (lf 1548459) (lf 1144046257687216240) (lf 1108013059601662032) (lf 1548459)) (node (lf 761939) (lf 9150539919346505515054) (lf 761939) (lf 761939)) (node (lf 68727329169461) (lf 137999849668620) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 319523) (lf 774708756708950046) (lf 1071965570347876366) (lf 319523)) (node (lf 97926090784102505085681668) (lf 9371846796239801221150) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843417) (lf 9150503894947532996662) (lf 1843417) (lf 1843417)) (node (lf 9372063017957162926262) (lf 1071946881670430756) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1400875) (lf 963869287243235380) (lf 8560262110191096102934) (lf 1400875)) (node (lf 127557845983428) (lf 9298059825442386935848) (lf 127557845983428) (lf 127557845983428)) (node (lf 16577781959) (lf 117661166649416) (lf 16577781959) (lf 16577781959)) (node (lf 17114800369) (lf 1130537660177088582) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 91264834125832) (lf 2483200005)) (node (lf 9002839869819446395028) (lf 14362894422) (lf 127555697705040) (lf 9002839869819446395028)) (node (lf 103366625961301253300994070) (lf 9150593961442522431532) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826438324271) (lf 9372026969911710318676) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5838659603) (lf 3211625) (lf 972885277557686284) (lf 5838659603)) (node (lf 4362575917) (lf 9371702681051725103134) (lf 9076870070726705397868) (lf 4362575917)) (node (lf 1826971) (lf 8855256909476329340980) (lf 1826971) (lf 1826971)) (node (lf 139104664461493) (lf 16845832206) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99517145063557) (lf 1116982328389730334) (lf 8707538824106122330132) (lf 99517145063557)) (node (lf 8412670172895966150788) (lf 8855392005370522796062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 9372080996614564446262) (lf 1892547) (lf 1892547)) (node (lf 16712130777) (lf 1062940781927301158) (lf 16712130777) (lf 16712130777))) (node (node (lf 11068532865973856059428) (lf 112155286855744) (lf 101166076264484) (lf 11068532865973856059428)) (node (lf 59929625468997) (lf 139649252048936) (lf 59929625468997) (lf 59929625468997)) (node (lf 108807456308923179341512744) (lf 8855446071655795523656) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3219847) (lf 1130534362850115672) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 107757508788232) (lf 4764917767)) (node (lf 101717107859607) (lf 17047249022) (lf 1108015263054217324) (lf 101717107859607)) (node (lf 1777753) (lf 8264961095818015064110) (lf 1777753) (lf 1777753)) (node (lf 62129856913489) (lf 16844423176) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 819742003734659206) (lf 3178869) (lf 1044916484389896206) (lf 819742003734659206)) (node (lf 4362592287) (lf 7895990176750040891422) (lf 4362592287) (lf 4362592287)) (node (lf 1024093) (lf 123157382692916) (lf 1024093) (lf 1024093)) (node (lf 66528440279095) (lf 1044920335634071572) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 88859811120685952352403462) (lf 1144006675268616232) (lf 1071957876316946452) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 8264916056523206393896) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 15033172032) (lf 7852564549) (lf 7852564549)) (node (lf 2056315) (lf 129754721378412) (lf 2056315) (lf 2056315))) (node (node (lf 11142328850567594852366) (lf 138551552344128) (lf 1062939679261327396) (lf 11142328850567594852366)) (node (lf 62128917192777) (lf 783720897457799212) (lf 62128917192777) (lf 62128917192777)) (node (lf 9150666052579047833768) (lf 8855392030659290234956) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3326217) (lf 1130538762373087342) (lf 3326217) (lf 3326217)))) (node (node (node (lf 5167751181) (lf 3178833) (lf 1071975465952673800) (lf 5167751181)) (node (lf 136901614280873) (lf 1080981571400237142) (lf 1044943972181082182) (lf 136901614280873)) (node (lf 123709622509781) (lf 7822338317239982850094) (lf 123709622509781) (lf 123709622509781)) (node (lf 1990771) (lf 16844980232) (lf 1990771) (lf 1990771))) (node (node (lf 1269899) (lf 3219847) (lf 882796790993436686) (lf 1269899)) (node (lf 175926223028284) (lf 8264961087021922041886) (lf 175926223028284) (lf 175926223028284)) (node (lf 17114603743) (lf 918834384642506806) (lf 17114603743) (lf 17114603743)) (node (lf 140204444672215) (lf 1098963531296833558) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 57727112241161) (lf 1135001675037114412) (lf 8707601875600417259542) (lf 57727112241161)) (node (lf 48933166948361) (lf 918826688061112360) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986815079) (lf 1080987063388209216) (lf 7986815079) (lf 7986815079)) (node (lf 9335178535360133824700) (lf 1130531062973005892) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1466419) (lf 1080973874818842696) (lf 1071957877524906022) (lf 1466419)) (node (lf 16309182611) (lf 963864884029161516) (lf 16309182611) (lf 16309182611)) (node (lf 62129722662957) (lf 9372081008709192351820) (lf 62129722662957) (lf 62129722662957)) (node (lf 3490077) (lf 118753161494536) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p36053 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7c3ee88ff109a229445b887310420d2c0ad843503a650b438e543383360a1aa18d1d123b601548f2942710d223f43ea940ea85f21c4a09815aa85b150c33f86510a5e17948f0542ba6c250a6077917aa84f0c2c2c58437069550960f3935ca847079c0b9542180220084a0fc573283b107419e541b8a3e1252a0cc51f0931505e0789146a82b4c8c43540b58022007421082330169504e4528820a82316643c793cf0a86193aa07d3f900e150362a885c0a8171704a04d3891179501e3bc94058c56150c362445b8612157c203832288b3116425c845aa663019c998540387ea115aa00c6850ae615329ffc40906454b7e18892dea7fb092c02e53fb86c20e342e0855523994fe601a8031214d4fde2c5843d069509d645287dc84e709cc1528274a7eb159c3a885dca7e7015c039800e80bb047c02e53f18ca21e7c32b53ef903a4fb647587eca7d711241ae53e9802a004406f53218022038202ec58300ba057239dc6850e761c72121c31306ad04fe09f80ad047f090c14e823e97d3019c99040e785860af415f8be881c7039c00e80e2a7cf15fc2a986810b7622f447e88e90de51b3e16f84f526f11b2604980ae8c671b3c29a86c88c5f18cc299862ea7cb138c1eb482b91ba20aa9f1c5810b814f862bb814e8837106c26553df8d0a15cc36353dd85de09b29edc09301c1490e91f92430cb649029ecc84d118d4f5e2b7930ea7ab23f443493be826f047401d81bb026d1c7e3b387650f611c6e38d853d0e3d05de2d08176a7a70c4427084e3067d212e14c885b10954f4648a883d91f220f29e7c5990f1e1c629e6c7190e2e09ac22a53cb87ee1a3a9e4c86b11c323fc47053c7825206a401653c59d221c9c74053a380aa4e8a9e1c01f0a994f062c793bf86160d22932d2650e5649429dec7d700e14eee185806106954ee640988e591a623929dbc20905714ed63939248a767011c05853b1824e16742a653afa75e41b40309042a75f014c02a920aa75b22d43ea44458132111420053ab80e2203e40793a991fe1f5a9d3c8b51179221e4528886a74b4e2443f53a386160d249d0c07110d223f43ea539f870e0db473d539d881e4e6e483888d91f222329ccc54d0ed21a2c26548198616047c40c886902ba1b841a55397823a00ec2ab813aa72b16442ec53938532213c48888409207122c3db47cb92061f2c9c8c8a90a194e3e16e830091ef0b0418047cd8f9a23da3b8c2c30ee14e361848320a7170c2c1a2538991fa21a29c3c4b709920f3a9c2c11d026d1dc63b087708d0f1da43435383861215541bc8320a7031f94408537f838a0ae2343c68709954df62aa837d0b814dee04980b0a6f34dbc286537789ce0c9c1e7537585ca030c086535385ba4d4a356c6bd0d5a15329b9c2cd0c161dd29b8c50f26df0c0c9b6c8af1162215a9b5c76509d21acc3bf48d989b6180446c5369912a201a05cc50d08160412059c0b3002a02e23dfc00f0f7e1ef21afc06506bd4d9e287878d26cb4b4445347f191f21fc21afc31308a2167c1af42f785ee1e5a9b1c569066d4d86093825f032605d29afc557026d108e093818f04be05d220cc4190846132a9aec1270b2e06440b945238dea148c2e0535b8ace17629acc4e707a54d5e35d875ca6ab0824137535385860c0a9a8c047084e02d29a7c09301c91e5e3b38796a69b0c44092804900594d2e1fa84caa69315bc1e5833e919f23f446747c58f8a239a9a3d341117d4d162bb804906754d0e4528864a68323fc407533f842a0a0a40bc595266d025604a82b88f931f2440b407781fe01da0f0c1e503c20ae299ed3130645226e469889a86b30c4c1ac533786260d6a998c313266d200e9988802a67715c431653398ece05dc2ce85a10f2d4cde2d1835aa66b16840ba53338126037a998c911114d4cbe273842aa65b0c4c1af531ba636143a995c3130b460d7a994c1270b4605da993c3f508611f9647587e4919723ac465532589c60f3a991c8ff10bd4c862d18174a63f232c475886091232444448531d8ff222a2414c90510514c6e96c88a8912f22c444b48958f9a225298cc865114a205298bc4eb07a94c5641b88f90ff54b3e29792cf10b94c4e42f88ff117d4c4634c82c90ee54c3e2f3862a8bc320dc47c89068bbf177c29885e0a61b14c4299864ca6170c1c485490f8b321c6246bc90f1222235a46dc0ad066610ca3e7c7cf11b54bbe16592eea6134b44480530784ee0ab40f45305825204ac15c53038eca0b54313877ea60316d433352e18ec24b82971c2db25c54bfe42887f9920a1fe297ed2e505fd4bee16182bf18214be610f92f790a220d64828834a5eb0c5418b84caa5e70274348842ca5e301941ad52ef89be180c3ba52ed84124bae0d382d105714ba626f8104a5cf027407a52e5a5b22142971c201049d4b8626f8772a5bf15cc19e52dd901a22d647e88188cab1ffc18246538ca614ec32a4859909e0bfa3e9c7d310b11eee3dd88b50a5d20be46e882e905b244441652db87ea10b246cc6650eea236496cc90512054b5e42792d59222200a969c919101322c440452d19222243a967c8fd11694b3618187ff921e244442747d189ea2ce2183c7d10ffd0c16183828b06094b2e26a82c102094b2627a82df02194b161d283cc8a274b1470f45118a26127428852c785b60c12962c3dd1ba9) (ReplayFast.packedGroup 6 0x47842c886730bb2153c2b491cd06b60c8aa40c1d303b647842c886730bb207f42b3947f85a209029f9d1db23a2509ca3a91e523c2164c33993f2a8fb51e4034547b8d0a1c5a1adc5690ace0d6c8e65479a05e018c8bd947928d55196a329474a8f3018c8bd91bf032647440268011003a50f43ad80eb228e0a1c185826128ef47949fb886b11fe217c058943f9b6250faa3ac587277d51ce2a18650817f02fc8175471824e2fa2219d3ef011110be21784b1086551be3e286a4a8d31c1c22c546786220cf2a32c08927da21b2a2ec5330ca1513e2c985d8a88b130425d8452a86b21c4a3486f49b63107c2108db1239950c61158288a85b08cc21086caa85708ac11182b8a827179430752cf8bca4b3a9f9c5d90bbe15a41cb53eb833621a29bfc59506260e449f553618a7e150401649038616092c9fb9443282621c2293c56928c90d6e20691e2817f477405f946706b605e42a785270b2a50cca1885d88a4f50b48f2835b26c246c48df805302f214848e88527285614f42c891e126fe05e48df85270cf2177c2a78393239a157c48191e28a4f4794029854f0a4e14848ef855b239a51142c891e1286a476ca138871114a20849f98245050d50d61c98868a85b0d6c0bc854f0b2651129b0c35b02f2153c2cb85d90bba46fc9b0917b285a50c68e6855b0cee477aa16c39328d50d6ea33835a9b63157c8f148e98792132a3a1c055284d0d6e1ad945d0e8520660c894568e8714848e887430b2650c4a1e93a28e870d6c2a791bf0336515a1add1df0ab6473418887430b2a0d6a3a1d1df0ab647342ac91e30a9e14848e880550e86165c2c991b123ca50c4a1e8393083a50ec03891470faa23f440c80a51b611d0e02a91df0ab647342ac91e30a4a14843a191db281e1f7c4268873284e479434285250a421f7c3ee884d114a21cc410834b286a10d421c944f23611d0e02a943d0726107403887df109a21cc1a58435092d02fe8ee80bf0e8509661c785da817f519c05f856502f209642ca945684b302fc47491e502f2474402a858b285614ec2cb8591236247848df825926ff476ca138871114a2084143811f048a4fca12cc179237e0a1c33c85df07264734a1e811f23ca162c02a830b0aca3c4c7888245285a074c177815f1036208c47f884d10be21cc19093f7075a45ec3168259039a4dfaa36c8ff116e14baa34c8a511dd50b67898f1103fa0a240e681c504120ae4179851f0f69240e3bc89030d8950ae2b2817928ad23a62b281790b26515a473c12702e902fea3380be8f8b1f1443246f391fa23a205fc0bf0b2a477c0bc942d23b650cc8e6803728d24794a1591b100a646fc379867d0bb2159c8f187270d02101c22d8865114a239c352821505091bce8f2858d023e0c248ed82450cfa1764299856723c61c9c340845b10ca229445d882111de14bc0af86f30bca074c3c0864f23c150ae05f942d285551a60bc91db237e03bc8bd945184c60a1aa19c595071e15a42ee542da86602fea3391d100aa477c0bc91bf28d246c405f82870b2247842c7811f048a4f0443888a510424fce0af81db21e921a633e85de817f05e48ef94692362163c05f91db050e015412280ef01e245ec8a3826323ca0a24a138437046621c48f188a50e4e1a0447786f4817f0a1c8ef943d28d246c42c7811f00aa0c2c12280bf23ca511429985690ace47348f1868127e6219445288bb104214bc0af85e510d14fce185945123bd21a68f081d3285902fea1e858f023e0154185826322f6429ca228569239a0f04190885d11fa1ee4434834b017e4fcc87a546980aa0c2c093859726c205d48bd826123ca4fdc43588ff10be51a4a35c0ef23b551a6185943d01d6451ca1f9451239a15a4a1d5459811201cc8534743a3ba1d0ca2c945d28cf1d5c8df545da37e19e42ca856528b951961c785d6a8c709840ba545b861200dc1915459a8b2516c8d854618bce1942a2dd1d127f2516aa2fc66b0b221942a2cd1dd0b2e51648df875b26c250a48ed5459a3ba165c3a1856528b246faa1dc311287551760cd85d8a8b7163c9d154598326515e33b85d8a8ab1a14a29c7790d89513e38e826b22f51d0e8ee91df0e86513c8d88053281e1f5c47f885f102e0e3c8e68309006e514619083c1214d513ea19942ba3b61654a1591bea89b1fe4402544b835e0ae21adc38f06b54ea69d4885ea89300dc22d54338b2a0c4c1c8835a8e87477c8ee91d10e8650caa1dc0472875511e2cb8191288b19f42ec5443823e163c0ae54398b2e4d823a1c055287a01c43ef884d10e60c2c3a191b1287247949fb917b0b2e4d848df5441a83650fe201841f06464732a1cc743236250e413091bea873165c093819102e91d0e02a943d00e21d0ca1c543d805e00dc019943ca87347942c7811f06161f5c3ef87dd11fe213445288b710e620841a5815d02b61b9c0e9852f0bc617948f08591285b19c432847438b1e047c02a8743287245eca1f87dd285a2294122882102b950fe03880eb005e00dca1ed147239a107c188856928770e4c19e54398b1e112c8df826301ca024c8a3943780664e8aa16c5930b1e047c18587d70fbe1f74a1688ff109a229433988b710e620848f094350bca19fc29754358616047c2c7815d0696091421a871ca867476c8df942928621d141319432a85b163c08f830b0fae)) (q (ReplayFast.packedGroup 6 0x1b421e87bd10da23ac3f690a721ea01cc51c800f084302f40434175824e05d40b9825703c10d5e075902e867b049ca314321a05e02fc1908381239a0c441c491db06ea47441b091bf092e107c023833d0a9e14e4298856f0ae6477c8f18357086a111c22491e522f615fc21087250d021bd447688d3103e230c02e85bd2362196c0c780672846478224bd1bf205e02fc190838923b60dd48e88361092e11243ac9418892f5144817444f80ce4cda1a4c90511150c8681788212362014c05f88212362160ca4e831306920c848ed902f10be1c748a3852322f6113422788b7239a1f7424b48b7817e4df43eec8c5114a1f74a07485f817e1ca48f2845128512086a4e91bf0642476c817818f293118e6184855527fd125e02380bf1e263c442e0940d0a9e154c8ef91e3084e0cfc9a488e886930c848ed902f017e46fc24b8639069247942bf88210126217c032873b269e46c4122811f00a60574411884d118e4d4242fc821017e0d248f2857f0c72125c8df832123b640bc2d391d1073a0154a13843710e227ec6dc8b97114a09f4462934f26fa1704a4b8011239a153ca4191e2904340bc190941723b51cee0c7948e869318e48df902f04c61c748a3934f009a01941a491d08e3b0c848ed80f1205d18e6291917a8bef4bfc17e45238642476c077902e892f46fc19091db205e02fc39187290e5647948f18685092e46c42c1805301de45ec131873b279e167c8f0949f23a1126e1859494892f1684130873a884b1a1c26580990801106e212841a864340bc05f949d092e10d4223844923ca45ec02891bf06421084a4d85228843091412591b1031e51c2190c0bf205e125ca4e844723ca11248bd91bf1e263c44391872523c617dc8d893fd103623fc42f80eb228e147c2108233093618cc1c68779239a477c85393f9061215541e083208bef049c03385a3031e2fa40b9825703c208b414445238afe148a24bd49d205e46fc24b80532922063c8d84497a37e527481780bf0c7245ec2fb88210e3a47942bf849728f1219608f81db02b5125e03280bf269e091412f91b1023e0574411884d118e17049fd85531b62478c3a98496904317dc81780bf0e461c748f2872523c65234a3c471d8bee527431c917b00ca46fc8178263269e51e22fbd49d0c7245ec03291bf062640bc05f87d70fbe1f74a0388ff109a22948d888b710be231c410811f0b060574122934f01ca451c00a80330e3a47942fb85c127f6153c2a9855523c650748e645f7862602fc36b872523c617dc8e6838d283d17de05f83090aaa0c8429785bf075a178c32c85f723be15b49ec471d80ca4d3c8a380bf0b3e521c39d838d23c647342a9840d06470c241914639a37e527405f943d2362160c31c91e527fa208c42688c70e3a17049fd85530aaa478c8e6875327e51c7631c91e5205e02fc391872523c603aca4691468c7350f48d8902f237e527407591470b3e1d1c05f858328320e348e683090aaa00dc31c933d283518e63a380bf0b06047ca208865114a22ec410815b00ba091438d871d0f1e19fc8f086390a5d51063a39440a87b40bc8df949d06263c4c788812700ce168c0c7835d17d205cc1c680eb04c2095c0f091cd228e479401b943d045602caa03c7df109a231c3eb88ff10be46fca4e8313205e02fc7898f11024e019c2d1818f06ba2fa40b9838d04c2095c0f381e1239a47948f083090aaa00dc191857f0b7e100c9fd86590cb61c8c39291df23c615b40e69406a947047c0ae5479a8f2451aa50c18f04be0a1aa4fd0f5285f047ca3a81db285d52768e8902f00aa0d261a4949b909a1f7ca074349817e16041858873069105de031812704d605daa2ac1e728ea4782478c56d28a9148e46388f10a455266a479428a92f154c39593e2a6a34df42e091cd0aa6478c1199350a91f049ca47549588720d2aa48c0532922049c8d85493817e1c948f18233051152460298051236245eca47c25f17d15236210941aa8c71684a31548b8bce1e3c32654898bd2132aa3cc03300e150fe46288a50fba01c2995c067265550f605f857f071a47341848361084250fc8f188650e4a229446293faa67b02fc201841f1b6247342df8309006e4cf2a1dd31327c54f663bc8628a5e31f7c9ec85bea3bb4f643ef40bfa87602fc1b091dd0b2a0c4c978902f237e4774a1e9478a6ff01949bf52f1a5e245eaa43c31300ca11441ae548589ce10b2a41c42706794d9e2799366a90319cc2ed48c991fe2322a1dd1d1017e50eca3c875523b951f62af840d0d4951e6a3c91be8fd323f43f45479a3ba02fc1b093ea91a323ac4685451a28e03ac8bd543ba3b60dcc81753f3883a125a46ac6431046213446a48418ad2107ca1d435b9222210414c40bfa3ba02fc1ad806522f640bc8df93f3287b1d6ca3553f3a37e40bc032917b28d60e449f545278b2a149a1add1dd237e1d5c8ee80bf23a251e48d8858f205e46fc026947d03360d6c8ed93f301e221c48a388a511de0a241439451046609148f291e3086e1a0439386f486b74774817943d017e46fca3c91b123a2163ca3e819b21ea047c185804d00223c4c7888289050e0824122825d06b608ac15c948102be206c47f885f287e4deaa40d1dd03a6076c8f085910ce617bc328435b8b1e047c18591472902057c40d882311fe213442f887328ea) (q (ReplayFast.packedGroup 6 0xc8aa17c5970ad6239c0b9814d0fba052aa16c577029950a62bb814aa84704e48f8541f86c20e3493d92a50cbe4742a0ec58302fe056a1ebc83b049d0f461e884b307ad506e2aa943b237d47868f091bea8330bc41385417842a02ca24dc05f0935503e0848118a8171a0422d86f51106218a970c03d07764b82a04c50d108622a2970c3e5110221fc991938925c1501e1048238a80b16840b95401841e3c429ffc6bb0d720cfa9fdd35f277d4fde9d293bea7e7141c08c53e78b22159433585d8a7c30ee49c145c58b8a0f929eccdb1274a0f8a9e7c67327294f3617982b8a7971d3414453c18ff24b2a9dac5510cc216ea9b9c59b26594d8e1198428910f221c2e1535fa74a0f929a8c0ab013546fe01e91be9a23157c1914afb95f62c640618d1095f7032c0628afaa69f032c1a55349883e519a007c00f01114d162b4833a90d31d54434533d8b261cdca3d400fa7da003a99cd41506954cd6215932989820f3a2e2c87710c1170e2e285210b854c4621392dea60f141408a5303874e01da786cf0d1e1e132a977c2ef260d4bb61dd938ca5c34e3429093bea3cb027c3df51e38e9e10c28f0d31323a1477e8e88555008222fc9918322a3b716049df4887910e23128e8c5550b7d47362cd835c87d34e941f451bf87764e0a47fc8ff1b6146c62b7833aa2f707cc2ed491181124fbc0ad49058cbe076c64848f191e2474c1b691e6920712e421648ff90e61c740ad48fd83ce16740b9443380e6076c219815e91ab179446a48f98e7a1a3a478c38306d64752476c59506b902e626a80b8884b4bd421248eb8b424f320bac18f02e923663b088d891bb161ca1748db8e4a4f9a469c127267120662b2881891770c44a0048b980c2240a458c30b27ed22be39293b4914b04749af48a38ec24dca44fc4e711b51dde3b08776826b047409a413b823a04ea099c11d026504e608e8138863b0c2418e431f86120c7a192c3090649057e08f815e82b3047c0ac434b86160d2a0adc11f02b51e263b187888f171d8c3c547878ec61e1a44ec76125dd22263b093108ee71d843b9434786160d1a1a6c30b06991dd63b087748f1b1d8c3c6485b8e6a23c241fc85b107d202e42d880a9003216c400487d916222ba426c8b110f91fd645887f48f8f21343e347df909a1f7a1f9c8a507e50e8e45283a28f8722943e147e7914a1f9a43dc8dd10f5209e46e882690eb23e443a483791f220da412c8f91049210e4828842906324144184879920a21e2422c911108920e648888388f83234c3e0488391a623b243bc8eb1105081e47f82068fc723fc3f147b991fa1ee2297c8bb0a5d211e45c852e895b228c2564845913a12b2421c89f09590fce44483f2874721dc1d14299908a0a62419c847053120c64218298840f20c410347c19066081a007c7c1001d1ee63dc800e8f871f0c00747c78f8e003a8a3c7790ada50122a1c5430c5543d62cd8242a14f016ca3a502f80c2510a3a1c3730e853c4e09293e09e231da49e541378aba04da222c317088936c603093c097d30c449b1442380c6108a04dc0fd01351a3e3b4868e836704a40d94173824e05ca0b8c12702e10eae18a83aa829f04940a7414d824a05320a4c1250291052e092814a82df049c0b7433986220ce219fc311067d17c63b585f086bb0c4c1ae42138256084a200c3170801051e0928146822b03ec08a477f8eca1dfa4fdc2cf25c10cee188833a866f0c4419b40bf80c602fa477c59f290d23a60319438918f019c99448b786224d12450c4eb2605222e15682a704dd0d162c0830b28160d12438c3f508a50c861be832090bf1ed435987b282bb160c08f826b02b9212632d85ba8f7b12b414c87bd1141208e03980889043166c99b47ed8bce18a23eec2ef25d91ef645888488e3b21344114639874e0f4a24bd3a70b7d0d5e28082f6864301049be93130c7109ae9d385c0817f049c1359334816b50242df408ba05e0c840bc91bf01160154a4891d0811702fc817832102fe46c48df81790116523c8bd946b205e02fc19091bf1e223c4c0bc817f2362022c03385a302ea523c8bd831301d6451c11580b30512120c247835c811702fc817832102fe46c409391bf02f24744185858106ea125c21a834b10da23ac3f68357228e02d48ed80ef22f6097c031933302de04240e9808b21e902d681780bf064246fc1ab914723a216041858375092e10d41a58871114a23bc0bf91b102f21c748f287bd0fba02d48f186810dea091440fc759050d1f761ab9147205e02fc8e8858106160dd424b8435069621b447587ed10e2229447790f50fba074ca2c47dda05e02fc19091bf02f205fc8d8871d23ca1ef4093817302de14f429882450dea1a048f1875928591ef619091bf02f21c8ca494357a05e02fc8e8858106160dd424b8435069621b447587ed064205fc8d88127237e05e41ab917b04be018c0b781d328b243d224bc0bf205e47441ba832102fe46c409391bf02f2125c12f806302de515443688eb0fda02fc817832102fe46c40bc8063024e46fc12f816f21ea074c07181090115125e817917b28d602fc817832102fe46c424b8011003a45ec1ab914723a20dd418591bf02f201b4a3b871d84c21d1c1434523824e09842d08170892f45ec05f902f064205fc8d88179237e47441858375067a47949fb886b11fe) (ReplayFast.packedGroup 6 0x507c3ea938923524acc1c69478a3530d848d4925ea51b14f4a3951a982ea488c8459135009e205c95d858302fe507c3ea88b52946091413a88c522e6518c2e087230e560a0c11992c0902f422c0189173008e05d491188412566205c946858f06e64e8c0bd948323e1205e8b9838f10824acc845881700ca03bc8d45173a2e6497aa12c03306fe50e28b9d17321165094a4a533fa67e04e2a12d08b01d65092a31c54f0aae154c8f892c1009252faa1bc57729795096a1292bb211605d4911817f2966160ca1b928d00a2166c8d4806508924cb2a12d08b29264a340ba922328c647c40bd8033226a013c0cd948700e251ec02886730faa4e243eb932302ea488ca1294799b624a32a12d42525661d6c1c885dea84b422c01994790a9e15a4a12547980a216449ca85db0ea20e3c960845b24f5518e028856b03324afe33992bea84b50e493d5349808a525a95fc75727294a960228575046e05327ebc38d269123762bb8049067d113e42883008453155c978417580a216748458fd71faa079c0ba817902e605c400d8011089e19cc95d818124be47c412d825704520ae40e185ef0365113e02881e70b3a517402881e70b3a05e40b9801102e2422c7eb8fd5089e4aec0c0925f23e2096c12b9462889f05e402893950eae497a0bac05103ce16748458175257650940c8867300c646a4227939524be1d6ca56444f80a219cca2e417580a2167489a908b02ea23741b08375089e4a3246ed08b283e43520bac05103ce16748459135009e1f549c4817523e2062c0b98067251a0dd48ed4175a4be1f5c9a0908b006a22940da855704ea231402881e70b3a063c0b98067251a0dd42c085bf0cb207f2028d2bf02ea237495d94b500a247c4a3c85570afa4a942df5479a96a43540ba908b118a09d4a0f9134a86709d4a5c541f8062013c0384051a57e237495d8051254b197c952405180a24acca4d8275118a52d486a92bf11ba4aec2be8175211647442df927b0a9e154c02492c129561074946941f28cd014684592bf02ea01449118053296a4354a19913480a3526c02891a91fae3f54031818b298249ec024947924bd526e845949b296a422c86a803102ea01c2028d4b521164354018817500a201c492f94bb23e2237495d87d72646435495291bf24f6012484592bf02ea52d402894b70aa64b042a794bea9831f5c99194b52116435401888dd25761554a1c845b22e64b04022823724be15d40ca814ca97f0654118814ca97b0124a3354bba1160144a5a90d5257e237495d81750aae52dc95254b9806201c2a5bc0310afa197c978d2f100e152d646e92bb2967422ca57c387254952b607792b2a93f076ca0e40b58afa197c05a549d808e4c42a17c18d285d525e0cc856b292308bc0a648dd82ea4afca4e90d511ba06449118589226a01cc0ed8910a8a3019440b54338b1200c4a4848dda1aa05d495f908b254a525c95983852966497c0ba88dd28a21d5ca19549791ba21a2a28d2a521aa422c93d83d106f6514246ec8dd23e24a941b0908b21aa00c4a4e8175257e01c43eb9323292e52d493d54978ac64bb246ed49d02ea4afca4b88dd254a52b493d9497293e15ac84590d5006252740ba83bb00e21f5c0fc93230bb24e342af8749258152b6a4b949f0ad643540ba92bf211652b4a5794b5871e52ce94694b18b0e52aaa57c1f90bb552b6a4b949d02ea4afc46ec5950b2e4a3491188dd226952ae01893a2a9530e942f854a78b2a176aa52c20904e1527e2b5814b008a45cc024927b0292422c86a8031293a05d492f947b04624b042af840d06461f7e43387df00e15276845949b809e44d29fac595071e4fd2a4cc58900a652460ed807128ef4eb40ad44218b0e4e8a0bad2bf084251dc95d949102ea4352a4bd47b24bd05d6a3b92bb005e00440bc908b02ea488c0bd91f124be0124022927b22e6524c94692a5077636c4078886b25664c8c3ad831f0512103411892c0a92b03c49595493a11603ac07891a926fe4aca0bac59721163f5c7ea9493235203ac077925f22e64acc0ba875b2861524e474925ea8ef00440bc908b02fe0604911925f23e20124022927b22e643541c09477251a0154a4991a904be05bc0e9913500e65192a49c0eb211551de845925f02fe488c0bc948f01d646a2210c179257e422c7eb8fd521aa1084a4991f129224aec0bf83752446497ca3b928ca923497c0bc947ba1165254959875b292251ec9465495a1160e149525493a1160d840c0817b2576488ca43928d00ce205aa48d08b286649eca46c37b2549521e845947b86de4a92210d08b006205e47eb8fd500d651ec95d948323e204740bd922324be165c4749135235201cc07580ef22e64acc420875b24f60a24184822b02ea019c94690a710d621b43df93ed0841520e0bc856b029a052c168925f0386520c8d4908b1fae3f54117822122e60ae4078825d25661d6c1435483a11603ac92f822f22e551ee84581791fae3f540bf81812446497c8f89479003a018c8d480eb22e608bc0575479845205d4298814d029608840e181e10572096c0b7547780ce168c0ba8229839208a40a35475871e0ceaa35c5a302e5518e0a6814b045251660e182b8a8ab1ee43f08080a8a30eec5c840b5816a4efaa21c575029951062989336a87b15ac0a5543ba68222fc2df54398812)))) (q (q (ReplayFast.packedGroup 6 0x4afc78d95670aae19642e0872328214afe25b84c5032a22dc024857711ba0e348f2d4bf029a08bc2164fd58b3619cc0cd874504b217647c0854f25d9262e79f8031009e262c95f941f0fae1f5499193891b623e647ea88b5294609148f24fd58a42160c2c68fc31faa23bc1c792ed1f014afe1b78387070a3e647e1937f1f7147963ea938901fa03ec6d88f9900ca037a488c1db0b1224424c5cf3f023e00c4027807305660aa40bc956302f63d7c78d93490ad63b8c06680890fd64afc0f4898b23c94afe33993950eb654b2066c17903b64afc7e74085823e1fa445a815b02b2021429480cd0f71559e0bd83870b0608a2ab2c4fb021d558e79f817f1f8555862a8817f0b7d557e2dd9313237d557626f82cf0ee9556e96b8300a8d7019ca3554b7870e155c0c094b6aab320ac42a5557814a322aa11c4fb28464b4c9ba54b186de52c2aaace7906da39f2aa9c0ed1cc955462cd9460aa9f0ed442241938bce167415482af0aca064c9f393b10df609c2aa6c5650bb5552e37f8452aa93155ca1d554786da0de47b84777814e1ddaa2fc5e728bd3df61b18f7caa8b1f8c04055439f0a3b9c7b282852a3e3f62773cf1f1eca4d247734efd91d23bf20c9c1270326548aaa0c0fb0231548e2b282af098a179c9f3854d0ea21d143475381a70202020c6c2a1055e165c0c685d921aa548c47386b5008a09ec11e414f808a053a9d0c05527421d0aa9fc5910c9954f6a9e8381070e3dd2a9ece7d06f239d2a9dc66d0b32522aa9cc0470d9154de13180dea9c303c4765485b896e13147388e911d2a15b442d86850ef25384215434b80aa0d2aa9ac31106260e6a9b1c0fd096e13140589363015d54ce2bf87290b8154c607e80fb08920382a97c51f02314d8607e80ff26c154b60788fb8aa570f041c0938caa5354a47c683851f2154a61b783731f451f7e3ef938caa4f1d2479155259cea012473453e984be4fa2a7bc4f529ed548e07e80ff0296049429b802caa430b7c180551f84620522a8ec07f020d184630886190a99546e2b7856d0851546626994c4aa2f140c38380db08ad5456180883d10a5544e3b585ed0995544626a9486aa1f1aec217550d86560e7aa7dc0d301b200b2962c61b09d60fd4240832729f610a496286acaa1713cc3b184d51085053e11b814eaa130c4418a83ccaa0f1abc35f854caa0b13cca0b9503a6ca1432a80c4f109e635f2365c53d0a621b2aa7fc39f072e1654996541785ce505aa7ed31d0a1d53ee2e4834f072953e626084bb08ad53de087880390061432a7ac2f90f694e6e937907506d249fa3bbc4d70d3e1ddc9cd91b6a3db4eb4a5151b787de11942095035a06a47b40bf91b6829f15d40a743af89560ebc20854f38c360f32a78c2ff29df1ffc3c554ed8b4205c29eed3dd120d53ae31e94e985da13ec3c654e78f9e19a2a72c5710295526e04e949aa9c7136c3ba54e184661b1aa6fc06302dd53762b88148843b04bc0df82970439505e2799416a9b706840e048a389b6228a231c3ef08c611029eec88d0825059e0b393dca9b31f0c29754d785c252ce27b94b2a9ab0b843c554d3921a51eaa68c2c90d3e1dca44bc8970881533e31e878ca99b082411e54cb89760f4aa64c56f28cd531e97e877282c7058c136542389f6508aa62c2ff29874b943ba484d89820f4a1e1c84d07854f469e8878a8bc30b242f08772a98316740b854bda5a21e32a5dc801111d52d63e988faa9671b6c3c554af859e137c2f98774a95b04f411d54ab87ea1152a4dc6910479525e04e823ea92b4b4c08754938b3e090aa46d2d10f15521e05181048bc3178410f548389ae1a5c3b943c7894e0f1aa3dc69713f551e63e68914a8e71bb43c554638196093aa11c2e7282f1b743c55311a61a16442ed52c18b2e05c244bc89712312136426890aa57715d40a452b38756132a93dc3190785497e3fc87eea44710b48f8c4292353011c8d85173808a051a89ac0bb0da209c286ac56b0291422e612807f1ba534462dc8e1e906701941ac42598ad20962417c58f02b51ef61f787bc902f160c029941d2946080417181df105e20ca142c40d1a2101468458175244645cc028817b235201148f84051a4be43548459135009e205c93d803700e209d446287d5116a05d491180512946091414292bb0aaa1704391828324be43548459135009e205c93d803700e21f5c9a09173042a08bca11428582ea488c8459135009e435440b927b006e01c43ea88b500a2528c122925f0fae4d04991917326924acc0cd91f1050a158c10a813880a3497c86a908b226a013c40b927b006e01c43eb9341264645cc0ba92230a42160c95d934923e204e410a80512566066c14252b3a11600dc3ad87512566116c96040518a42422c40b927b006e435489a804f00e21f5c9a0925f22e605d4911858325764d248f89385036a1f5445a8051048a05640e98673033607f28eed3891b61435640b927b291a422a40bc81721a946a68b981752446422c0bd817f23e2497ca4b92ba902f45cc0238175244644d48458817257605fc2c191a926224b042a9941725660e24395941f23ba1702a0bc817257645cc02391a926224b042a981752446422c0bf91350062013c20f94670aee47c4a0b87d7295e01c2a0bd08b00624d04a0b8138a35305d4911908b102e4aec0bf913506c2) (ReplayFast.packedGroup 6 0x64e0c686790aca05e42c987450bb23c0c39b88e9008a0cf20a4c18d02f2064c9f381490eae3c0a0a4c5910bce19e42b282a1055e049447481cb008a00640a4862b2a46541c11e4193831a097c2b2817502f23d0c78f8fbd1fba05ec47481cb10c63d94773802f02923e14a8f821506fe3f64aa186810e4e1f120c6c18d02f205c40ba8fbd04be03bc77e8f6482e3165c47e81e70042018c0c98170831b05e443988e910c600449c3818c90e715940bc867904be33ac05f874502ea21ca675c6351d9a15940bc86790b2e1764757836104be05d426484bf055212dc262879719d63c5475c8f27009e3b3c2298f0d1d3a10dc0398e0f1c2a18f4a324ecf9e4e161478a872306c2165c1898067071e4cb42118f0b086a00bca05952699d712fc766856502f219e42cb85d90e463abc1b0825f02ea131407d803519d60c4c033838f265a108c21a845727d23db47ab8f4f0b0a502c3a48f6899d705d407e84bf098a03ec2298ceb00c60382675c56502f219e42cb85d902ea33ac12f487390e63bba766c25f0cf215940ba859702f2091447380630bb233ae67587571ddd33ae3ab887381de3d5a12fc6790aca05e412f85970bb21d5c7384439a8161d24748425f82ea3a0412f8e672aa6097c7338e6d02ea3a0433c856502f212fc15482af098a1c74781874508ae09dc74a824b0876349212fce6d02f210e412f8f030e3b0114474425f82ea3a0433c856502f203f425f84c501f61d149a48e951cd2163443982450e3a39d49b1825f00860044070843508a616542ec87230ea2502c748471d848a05e42b287451d2a16349a48e691d0203f4023871d016202bc74893c5080608542b086810d4a237c379827b0dea149c21b8e7890e712fc26280fb2666038c0328452887339b40ba8e810cf215940bc82a1096e0abc2628e650872218c7818e690e8a3a5438e8241278a3a44216840b04321d5c675471d82f215943a28e950b1a3a0425f82a9098a1d449fa85df27ce39e422983611d1a1e5c0308437284e38544398e111c1e18f438e86dd02bd218e02488e8887305d433c84b7098a10ac73a84391ce215940bc87510bb214f4a29443984be05d47408e65081201041848e6d023e19e42b281791d22157c22d885d10c6239419e87451d2a16349e2868128fa1a843dd82190eda178c78b8e68867b05e415082af1e0608f40e590d484bf05d4740817906c20d9451c8e7881d301740ba817901fa03ec767825f025a15c447481cb008a547c008802f02920854074833d2a4a3a147408e651d2215541be94390e56218c47280ed28fa399c34095371d290cf619e843901e23b7a21cc17f01e23b3219ecfb502fe3cda074c05d04be15c40bc81cb02920854767951f02ea23a40248045002203a419e84391dba3bdc7798ec91dea3c0477f87290aaa5094204868128dd3b7607780eb1db910e67408e6501da399a12fcecf02ea05e425f84c51d8a03a412f8e671d0a3a0421c833d11fa3a5422b8e8d087619ec73e865f1c1d10e67678ec504be3a140bc81751d0203a473384bf098a019c73c955508aa10e41ce8d9e9d9719bc795425f82f205d47678ec501d23c6c76580ef1f6903a607e84bf098a03ec03180bf04be523c22980e89d9705d40c08f151d8a3b3c76594e106223c5409380fd01fe011c01680631dd93b2e0c08f151d8a03c47658f1501f64d8c9f48eed81de3bb2767cecf1df239c2767c17502f223a40228e711d9e03c47ab418d839615c433c818d0c5d3c0e7818e709e3f3d0c0bd8f1e9d8b3b8c7628e849e7f1c4c13b47c58f8a51f2795c59d03ce518278dcef703023bb278bc1cb0c553c0e795817b1e0d3be67ad81811e0d3b8e7718f3b02f63c5a771c17f03023c0a762ce6d02fa39a2744ce891f4d3abe33c85972a993a267be8f948e8b1d14a274a398cf21594a53498b81fa03fc2a28547005923a60e594e480bb01747d547eb8aea52fa3e3c7e50fb11cee96e938480bb0174757442381fa03fc0938067005905d607d952e819b4eac9c2405d80ba3b12042c17b00e101767448f5f00ba00c4039818f019a108c78d817503ce0214a35830b1f3105d602e8031009e01cc7e794b71f861cec7cc830b02e91cee4748597097e1314033833d266e4cb41c88456884701cc02e80cd2646063c01884c9096e0f4c25f84c51f7202147e781750e764afc03385a31f020cf499b932d237e115c1c88fc282eb013c7cc836f28ca429c0e9886d0a464fb40ba808708463be422ec06304be05ba211c4bf098a02ec21e80bd08ba28e43df4085831e013c25f84c501f602142ce81e7084651ac2918ef908ba3e640ba88b1087a21cc5998a39017a1f1a066c18f009e21ac0668fcf010a16740f3842328d6148c77c8f99116205d2066c86b0fd6013c04481d328d63e641b790a680bb00c40278073099212dc1e98f3f023e262c77c805d2ac605ec7af8f1b269215ac77180cd011e003c7dcc30b06123e6495f8f8080bb3cfc027807312223f3c042941f275a0172042c4c9096e0f4c1b0836f070e0dec1c28f991f863e047dc856928ea2fa400891cd0ce6120c293405d80e6013c79f89111f9e262c77c8031283e1f5c3ea827526464e2404288c51b623e6497694a300ba16347e180511faa3d7a976c1d30062132425b83d3048a055c1258f5f00a23f547e191bf1f02)) (q (ReplayFast.packedGroup 6 0x20662cb88189163017c4584eb9a4ca1c94394924e9d570124a144ea980923c4a74ac2ed25aa4b4427d878b021a1b4405d84569d2313441ee850e9d1b1374a8e4e8189aa0b1c23c850d263a54423c5c2ed0f1539f616784df0ff24b64082949b13f539e626b80a5059e041273ac4f728e539c627b82e10db653bc1824e6d89e61432734c6bb0859399e2788e6589aa1432730ceab1d52132a72ed2d10f12091c1ad4db589f2031408649a18a1a216e9b2878a9093225c3c546a38586520a2f3c4df020d170e023841b299116ae17c930687970f241e584ca84a7160401b855504a64f8c23a846f26720c8a129c037117e22f49919389064611941a5425184a60a4412844bf80a6507224bc5511091108e23d847908de36d21c8c66f2aa1097e2f381758b3619320adc57f0e4a170205bc05d0cf602da0a4c061016902de0a48e8501d202dc2bd815b1cf2097c026955502ea0e449f193d511790e460a48e8500ba02dc29d85310aae154c7348e9103963ae20bac15b02923a1402e9555016e14ec298857b02ea154c2d58e910d463ae20bac15b02923a1412f9555016e14fc0748e7d1ce23a342cc8e950e5205d212fce7d02b639e40a48e8506da0e4405b825f26c10e4602d8e6084bf00bc0ad8e79016e14ec298857b02923a14074805d277e21ac9919341072218b41d6825f1cea5494023832b0666155c09c8e65015236720adc0b702b6166c74682a90b3e3a542d18e6d05660abc0328e6103d2399c13b81db049631620adc0b70b363a342cf8e950b4639b42bd81491d0a03a49b084232a623a043948e6103b601640ad88b5117a4df4a9285571cfa197c2de4423816e166c154859f1d2a168c1578e6704ee3984736824b1d1a0acc15481db03d23162150c6370de102de24b8149016e54f47424171832a547a05bc49706c2052474280fd01fe02dc2ab85531cd23a449a694211cfa0e0c74040b7892e0d840a48e85016e3a4473e836d070639e47409421266d02de24b8319016e3a340a48e8501d20a84008952502e24d0445f8e7d06c215f41b683830cbe39e474085bd06ba1c9476742a18d22125c1b0805d1cba0c440a48e85016e3a342be80e905420abcaaa94c91cfa0e0c32f8e81083e399401c84230396218c78981950479108e73284231cda1a4407e82a1055e03fc73482410432268409c802d101a013445a885a892f052474280b71d1a15f4074805d1cfa197c35184971d22154c2df88bf11824d0443b84bf1cea0c442b785c31cd239c40b8898b0c5a0eb41f24e718cbe15f42df88bd116a004402680b51cf2108c736885b90ca39822e1c05d10c6065473844bf82923a14074865f0afa12fa24bc1491d0a3a342be8e7d0cbe03a424b8e75097f478472e4497892e05247428e8d0afa39f432f86a3097e170a351c1491d0a03a402e81cb0722552473445c3883a52746d780a51cc912fe1888e7d01fa03fc1c68e79149212fc1d6832b005a01349fd44bfa116397224bc05d1d1a05247428e7d0cbe15f407484bf05521de424b85c3117e23049a0887707221a8c39a879700ba18bc1d68e7d07d6208e28387b28d471de43178dc5228e1a86193839e892f01743bc8e810d22052474280e90e461ca47388e9510b64f7c10a82311cba39a401d8557287604e20b8c02f008e04e410c8e64816f125c0a48e8502e23a5402e85e701d202dc2b687790c56072c1c88e692682155c45f953302e902de73e849702923a140b88e950afe01742f380e901fa0abc26280ff1d221a3c39285530d02170445f934111c20e443508823062215bc675854d0c5a18ac9a68017064e1db473486a3042a086405b8e6490473a1474a857f0e4a154c2e088bf2646208c73e46a182923a140b88e950afe3a44392849701d2154c2e088bf26820e4447093230d021314157868f00ba179c35088239cea46fc72e46a1862215bc2a6862b002e1db4a6484030d41125e0a48e851cfa0e0c0bac1751d0110e624b815a84d709ac0ad439182923a14074805d036a072c72e8e69007622920b8d48b00b905260b88e710b2201740cd814882e33a340b88e6d01d20acc1548edf1cc105c60b8805d01d206442cb88191cf212fc262873d0eaa114c74a8e81086e2ed20b8c05d0cf20c4c2ca882303223abc0b880670846206412c88e706c20e44746932d005e1c8c73a82450e0e3a0421a8e950b0a10e23a2c19b0e89208e73680e905660aa473088231d1a3b7e0f481db16ce066c73848239cc201642ca805d0cf203a42f394610c9a074c411815b0b1a1e3c74a48239cc220749f688231cb93b7676e8f911f1a0ddc7b84edd9dba3de41b58f749dbb0d941b18fa291ff158c47f4ecf888e3a52766d5471f1a0d9c7ba487380c221ca47fc04311fd3ae63bc862a99d700849e148ffa71a4c649c248738b1e23fa407c80f11491cde9a388a4867b22d49c4934f205d097e2aa938c83274c6c3ba418d84f6038a0a4c5650eae515a074c05d097e0aa40748679031a064c0a486350f2e0cf4781825f0ea212de3bc87ae84bf064c2628175097e21cc2ca845304be063419e87371e061d5c25b817b1e8e3d2c6758f30896f132425f84b7098a3c347938f2319d710dc3938e1090e7063419e8f030cf215940bc87570bb11cde79b817b1e290cf61548193029218d40c6867902f20acc0e581e903f9) (q (ReplayFast.packedGroup 6 0x28cad48ef6aba30b84ae3543b85da50eaac5c2e12b150ffe1ff868eab9f1da410882b8ab9b15042a3864cab9713dc70646a18baa123c35055b9857a055a974d2e913f60274adc55c9ab5a4c2c77355c78bee3bdaae2d5c51c394c560549314ab8b323c31e8e16ab87120ca0155b5ab6a213a971c6e125c5570616d82e11a7556fe06280f4ab7b4b44a9694e8ab770f2c214552d8c6a07a2a0dc2f328353a362ca854c906f0bc4a96482ba9b620ac7464299906e0a62adcc6912a8555beab787fa84270fe41fb8212829b15ac0a655b7841e1aa478855b5a5aa5592ad9c65d0ee956c62f983d0ab1f563c2609376ab5f137c77b55ad858e136405481049e870b947a154c1a9da53043cb55ab8ff20412a16c049285956a63fd883704354c5698a821e8d6f1adc2a65547aa8e213aad3c2bf037d3df63248f7cab4b004405855a385a6554c3bf55a1847a011411d559f89f60bb4086559d85a61b04274877eaacb0bb4ab2532f866602b499743d589ce0f542608430a8770c0496b943aab373e1413185aaab3312e408a5597869e0e72acac1ad2605525e3489496ab2715ac2b3823eab2312041fa958f864e4cba0b3c0d702cd56362b6862a907f20fc47d558ba59a1e32ac4c7cf0cc55256a7482ed09f65252ac3c2392ad2052aac2c5710c55512e3b5944aab070fd424084e7064e10a2ac0c53b0c5555fe06b80d1005955f627395429f571da47d5534b89ce4d2aabdc4751c5555e605d85aaaaef1a4c3dd54638dc2518aabac3fd099555ce15f8302aae3201cab7c7f101e951261789448aadb288c512802caad73f0c1e9513589f60bb496a92d1226955a611c85750479559e178826eaac70194072416385e2058a7a5c2091e95558611d82b92aab04b40cf81beaaa708ec2b891ccaaa33f0c15c554989d6186c3bf4809923220246da5547a5a21e2a0e0c82b038153662b8930e9cbb0bac4168e5c82af0b84181415582ae0554a6c554389064b6aa9ec503022909c63808270aa6f0c0c97f9518aa674b944fd441589b210520efc2eb0c7a077a20ac0a508ea1052a98c4e7079954be052948eaa5b140c06d8114aa4f167c38c54a781760544a53552585c60bac69d5523898612d4215551f8a0a4bd2a4dc5912935497e92f80f8aa331364a8c551d89b20b04a8cc0a5020946de05291b6a9c714fc2a2864ca9c3006401580b0a9a7167432754d18b2e17627eacfd5100d533e16792e8a9970fec37c86ab23c152fe05f8f84a96f3e143a087b6a5a70bb427d92d329d152b61b39068a94f08241365425859e50929e1c2cf09be4f0aa4fd3950bb2526e2c98796a91f0b3c974880129a54f9e31a93e6a9171004265548789f20bb473a80cf25a551f617594b2844b089415c547592160c1c73c547382a640e2a37c2090e0209baa32c83d04a151760ff9459813a09020b1c0d702c5515e18c8410a8a713dc766544f85ea4baaa24c70701b609c2a1dc4fb26e950e626d83bd0ee950a6a7688c702de018c22c5425a5d227ec7ebc09d1fad4ee69dc86a491a7141417c88d2a843082c0498238a83b0b0c3b9541b8e261e5aa0cc84f060950462fb8100a8174bfc9c753fb9d5608fa9fac2d11e3e08e29f4c57104814f9e3688796a78b0a9c0e852d3a5a6043289ac78b226a04327eec12b1fb948a61e09228a7871dd498585e6a75b12bca6553ab8ed606ac15c53a185a2051435c823a9cbb39740ee537f8bee4ba29bec375247d4d9e96b810ca6c7137c167936302094d962258494a6c74c2c4fd482b90561ff29b0c67b03a14d3e0318172a68f119471a53398d8a08f298fd31f0c1d4c6e16f9319aab636d2983c32707a14bb611f8eab085d2b8616e82df15c14b862ea943ca5bb14c4a2e48d391a6018c08a52bf819603d2932c2ad053e08ea8f0c20d0d1d1f163e28284a39b08ec11e9147808a052a845c2db060525e64bb89790a992a4607a87f58fea215a547ca8f152215321abc6ff06ad3f76105802c9e63139c1938f3108513f6615c8fc309953f5e34882409fab1fc407b4f718e223dc27e7c011265a0e727e1c3a5074e06ca57fc2df05b62bfa7dcc2dd1f713ef697f83049f730b6c62f4fab841a0ae27d3cf1f04813e6615c930503561532110c2d104425162011c02301c93e4696e81388d171a2c2a64f8d852e07727c2c50505f21e5a7c0c6a511ca211a7bec64b0a993de611081d09ee31c2c2a64f6d835652a2793c48f1e4d3da616d92fc9ecb27ec04e8691085d3d7e16f810e9e9f1924a544f4b85e20ae27a3c2f503d13d0e0678f3789f20432798c4c107993cae30094e29e4f0c9c2174f238a9a1c140b4826e9e3f0ab40e84f1b844a0742382c6fb0e0a153278bc1ff04793c5610494189e270d8c9704f0d8ec64d9a129c36704a505261b681489223016448844b78cf612da250c5832ac10ebe25083ae9e170b0ca8c4f0186e64e8277fc05b28c902d61b680b49dfb0db4a0d4ef986f24782766c2eb299d125e2be849682b7154c0ad4e899d9a3a223bbc2c90eed3bde16394869deb0b44a564ef380a6527a1f9c30f07e51f0609187c0840f048c10343a3861a0e8a777c2cb1d191e2e27d878a9ceb0b9c73a45e7859e179a0b8c57502e13abe0c88eae905f01844174eed8aea547a773c4d729a109662ca82589dbf0dfca24428580820a12767c0471fad) (ReplayFast.packedGroup 6 0xe041ba8f511ea6167cb6441759ce63cb477881971eba05e415182b127fa22d445e81752dae0d841c4838106ea3d647a88f531d9e3aa4b399436adaf056c7b5814f01d63b4aa95c7690eca15541c085c102b61c8cafb8f6a82eb065c7ae8f2d02f23bc49fe88b5117a206c99185831ce607dc0e58f631d4654ac7a896d706c20e241ba94371eb23d4c20e81751ed63d9c39285bcadaf15447968ef127fa22d445e86d10b065b5c2df81752dc3196c7b3552b80621544a9556df87824e32ac2c76b0eca56120bac76b0ece05d2ac2c1cb2b095b7622387208b7b154432d85bcadb73edc1ba8e82adb31d943b3851f0f595b5e7968ef11ea622e47b756d5adaa3a0c7c983691ef55b56b6a8e7706e63dcab6ac36506fe39eab69c07312213b3e2bb8eceada3112441947298e523dbab67cf5300c23cb2b66cf3500c23e3ab65c7291eb15b263b58769024a0c442bb854c863b156420383b90639064e1ee860103255b1e2aa836727c55b16203855f0d495b0e2c185c0869b017c21e834c80030d8c1dc855b277e00049c656c18cba17940dd860ead7f139c994d329086110e62c18438ad7b39b4b5dd36d21155ae6052956f2a315ade17084d32d2d5ad631e8f0cad670b7c27a9370a3f70bbc8fd40b990a2215c3fc92d910fa02e44fd4461814a533c98e8460ad6300fc2b0813aa5d70b4497593ab0ca1022603981db01115abe8ee87d4810b00d404253bb8b1e4eea021c043027546ee8e491bb080e47029bfc2c326fd5ab62fb92ca88c3118473356aba9863032a77c2e109ee53bcb1f491989e62464a6a56a9a096101c82c56a789c210a2b52c7f9299d5a8e26084b308515a8682a91c502f647f242dc4f310b55a7e2738428ab4b0074ad242e581860b9440152db89c211fc96d4f7985a20ab47bc569d91524b64ad8d5b12ab95226a8d86290ed65222b4dd4cf289a0432b4ccef7289a36d2adad5b506095a5e161936f1cd9530e1618603298655cab4ac6b52c195a4e23c8510ac0b0c04b028856ad231654121568f8b960e52a54c61329515a3631086bd0efd5a2e17694b2ad130af4180446789e2119c28653dd9dce1a7c9ee564d85d62682a37c27b28dd094e02a8252896f1d3425b55cb85825932a88c4f32b953d3e0d78f4e87ff0b1ca88421184220ffa40bc17f102d0876162821c8327134c0c94c5785ce315ab3bc2c12ced573e07e95cead0f0b6c78554bd89e652f42865685971e2dd4a438aaead0711a423b84711b55318617082dd05b63182b40d06106f241eab3fc47908d230e2b3ec23b293a08e2b3dc2cb020d5936165964cacf34d4c5744bed9dde2fb2b3bc5f7020d59d63fc8e78ace7107411e5671a616228ab37c2df1b6923de16f88f686bb01941ae566d8b461532b35c477182559a60c0921382f6484ab33c1b10be15996b098338ac875904830964320f5598e298835cacc31304259842cac1b0b4c3bf4919ac1a246242dc85b0a1d597e2798e6d05c252f6a5e88a6acbb13cca6a565b854a0a6c11d565989e60b849b856578a2259569b68304aca708347884097812e02c2b28c48f0739593e1708f0cac9b0b3c603564b802a082c0559586a6a30fe49a85625841a5892b24c38124d93d2e07d8f4aac8f1874ace56458582041ab20d64124ea0da4940564386ce41aab20c375070249a2b1fc2c302ad58f62b88630ac7750dc1e856398ace15ac11d53d18ad2519a12ad3d104a958de1709378ac6b11c42348d68ac670b84a63563188e211a4718562f814a03d2b09c0492c2558b626884cf143558ae6fe952f1bc958a616995070efd268627989a0ac4f082c158820d291551e6a3c8732a6a3082c9a856178a46585c14356258d623c42b11c47908d211dc6dc56219d5610ac11b8428ac3f0b4411e4f9985a23e62914d229248158766aa8eef1809586e3fc8eeeac3349f4947837520e5585e1798796ac2b15bc19b53cd854a0a6c120480389ea200c08651fb9ee21e5a8e1c76704124f328d9d1b3238605f40c09038a38740a40bf91aaa367470c8fd817b20a540c6b0a903102fa06048205031a06205fc8d95615a3ce41ec0bd921aac270b440238fa6a8334b54a0c561185b657fa4bfc2bf058625fab07c4d309a2355ab06c87d0a1d582e9728304ac1314f429886c4a98f0b0ca6356078d460b0c97e5569a5b2228a99cc47908e235ba342c23d0d0a55a499c560590fa1442717c46908f211c4717560388f21cc2b00c60b1e15008e23484791af1006e00d8022abfb0ba4afe46b78d521adaaffceef25fe55caad4c2e1259a52ca415c07f0c0a20aaac4c2e91b69245eac48916a9bb3aaca6e83d0a62b02a4ad495ac8d371a6c98a53099d9a4c2479555fda5aa20e41ad810b03aa0932afdc3f51d291dde3018776abf3159498755f78aea1b1a345d2f50d16132a888d0ef222206047fb55f5825600a400f80e104ed57ce0978bd4abe313a421455efa59a39d2af6d4790e6157ae26f95deabd305f483a55e78a06500aaf2c2bd043d578e1618774abc31be41fd8452a733167c9cc480983420b14418421785da2024a5941bf905220c410b81beabbf3ef477b55dd85aa0ae2aedc5710c514c5616393152b59576624e8104abaf18543118f70ab871bfcae155d58e021e5a95fc46f257d0a6605182c72ba6086c25182988d131a2436355d3858e))))) (q (q (q (ReplayFast.packedGroup 6 0x117c201852b1cbe06547564ee1884215ac29581410ed61da43b28767024a0ee4770471f82823a6c95284c3096a174421488410a56049438f8fa90ad65b5c7d696d907823a9ab6cc76b0ed21d943b38ee19722252c247848b0a9a1ce62e487ac8e3f050474d92a5098612d42e8842908be100c420852b0e723eb475383c11722123c245871e8e7305049528fb10a5615c49cf8e7f032b1ce40ca45d182823a6c9528841068214ac3b28ee11f6239fc02a80371d4e5b647d48399172a2e7c34b85d0adb305049528fb10a561dac3b48765024a15acb6b8fad078259b4afb56d78ad65a3e3b587652ce719dc314566d975e252c5d2854d0d2e172c5d655f78eca2e545cf84070d2e3e943aa8b9c9dd700f4b6f4ee19d363bac77044218ad614ac3b587651cbe3ac401b86290cd610847594eeb87760ee47758ea2a6930d041cc4eeb82823ba69cf85711d613b8674d8841068214ac0a08b91174a3b849a483989dc321040a0894b0eca2ebc2958b9106821dac3b481251dc21a5c5d683990ad6187a770ce9b02824a947b54e9b90820d0429581411db63a6c5c88ee11da62e941cb81410eca2ebc3a98ee90d2e1d645d64ee19db63a6c420852b028212d426184312a4615d477595f71dc13a6e1dd8e9a9dd71d3c3b38b91175a2ec42408ba7267a1b6c77555f78ed61d942c08e9b1df2196433086291dc95616b47854caa6b174ca9a4f898aea3e22a95c2312a461b32a93c7590e3d534e3b487670b42098438c5491973e2e5434f8b6aa7fb1dac3b381e729a54e7e02294909f1305043b48765254a548c3624ea99b5218f46d1461f8b961532295c3610c3e22dc2958ea906de0da47bb4ea99cfe0d8c73b452b86c2187c45b852b1cf63dcc1bd8f8e8c3f0d8430f94371083131c25a83ce8c3f14ac42096d51d5205041b0861f0eaa177a420cf891d5214ac42091e3a3c639ec7c783851f253e26754836102823e2430f85dea3c7478c73f836b1d05478e1b783731f49187e0a084c7096a187c75583ce9f133aa42958141096a130c7c4942d23c65b527c4c2a3096a0ac426186bb085a1d6c11e461f898e12d430f83d29d533aa42958ecf9d0e3e5c1b78fa89d5314ac2d6d39f1cfe0dd47c7452b8a56549c34283610b5a3dfc477c8b70b7b050426384b510c60f4a2d7c6a511be238c3dd87e5001a02022d6d52706c20e1c1c485ad0b7a16bc0bf88ef26623cba477c1250aee062c79a45bd8e4616c4b6485bd0e4a23bc7548fb08b7b12f41898125096a1dac26382b70aee4e647d945b18e461da43b38f7b0b624ff47c545b18e461c947a88ea91f1116be7bb96c90b363ebcb64857b028216c42de85ae8b6322dc1d681411d5606d445f88c90b62183e2f2865b0c1d16c60a085af90c63eb22d6d52706c23ddc0a0942d286e3b3c118841d1eb114aea93868506c205047438e771d5650b445b94370a5616c42a885530b5a16bc7458e930c3e1aec5eb452baa4e39dcb64859b1d1e12f41898125096a1dac26382b70aee4e6474b8361286e100c45b83ad028250b410a8eab036a1a1474395850a5614b473f83830cbe3a0c20e8e930e4a1a9447188cb0c1e54aaac2c1252a4e39dc2bb818b1cde5b242cd8e8f097a0c4c25a876b098e0adc9cc8e970d0a3a1c73f811f06c250dc20196c90af60504a16821507063a0c20e8e930e4a1a0435288df0f761794a95c8631d15549ea938379070239faa93c6852a4e3a1a342c1250ad61a12a93c37b1f51516e3b487670b3e5b72779c03727c1062e3b58769062659b20a0c18b02811ce69898ef2832b154c2c093e323a21c8c32c8738828306540a047478ed21d9c3a393fca87f1da43b395269d531da43b28ea8a81b39fc1c18e82a7fb167c22387169de715541c0945a9d9f154c7d847538ed21d9411887532bed3aa611895f69d1b0f4c45b490f8cde5612044c05301111a163b5876906263a322e8d43f2d8d05d61899398828339cc79681411ea25b240ba8f530b2a166c7ae8f670ba25b242cd8f670b2a3d7434288bd116a3bcc75f48ef8eca1c8c39296cb1ed61074b044685ad9216547ae8685070e3d520bac175032e3d7239cd6d91eb105d67398f2d06ea05d434291dd11791a16250833d9ec619ecac241419e5a05047a981971eba155473983690b1e00dc029817925e205d632c95851ec619847aa41498ece538a0a0c76b0ed2049418981411eba15ac74641419e5a04940a48e7300a605d47b7858d062605e41c081410b363d9c19e91d10ba3196432d95851ec50cf61c0803700a650fa0a0c58d1ce600dc0bc876b0ed204942a6857102823d8ca9588bf26464f847aa4175862605e43b584c70ed20adc25e84b50ece23bc228859f27320d8439087170a9e1744122872302ba3d720a4c1790ed20aac3b382b104da065c7398f2d1eba3bc42c181751ede3b3c0a48f510d0a0cf47a9859f01de1c842238f588d0b15543b4876723a2170432c87232b0a243cb708f62867b160c029833c829339cc0cb8f5d1d9e160c02981790ed6131c15b84bd096a0494188857727323d4c0a4833d867a22f20a4d6c90b323d9c25e8125062212d43b584c7056e15dc9cc8f531ce6065c7ae8ecf0b0605e43b4876502923dac342813d039657dc7b18723281905262a981491ea91a1675482a30eca0ac40a780ef1eb21ce420e86849d9f) (ReplayFast.packedGroup 6 0x4c8c45f934307823ec425a876509863b6c218840d182e28646f185fd0a5e180c34985ba8c6306d41a38001063e3ea42aa852b1f5a18c47d785e50cb63a9c1e0931f1dd518c6000831f1f5201043b587670c61190e2aa852b0ed61d9c0ca8fad1d4e0f047758861119617240da860f1f5e18c63148f3502fe39fa2e4c1411dda3d5218fc8410ad65a3c2b58001068e21041a0852b0ed61da40928fad063e3ebc2c385e50b9215342c985971f663cd4b668ea7023e156c185876707823bac42e93890f764eeca1386810daa1b8c7d28fb10e9e37f22e4c0011f5a0d1c4208ea70782285a18fc6710ed616443b3864c80031dac3b38001063e1644339864c863f0d1c18f83b9077621040ca8eb0863f00041a388410c620c7c2e48fc527fa3cf42ad852b1b6221ac75693231dd50c7e3188841068214ac321831e8caf1d643d74643800218c49fe88410b9201043308f4102fe3a2a318c675000118a60f3859d0cad187e2c085552abd0d2e420819480b7016c7894001908200041a581951fa10d2e30f8001068e0104420852b0ab60ee47478037271a21749919389117e19f474783410ece3f241cc858102fe4ed46cd834b1ece3d1439186db29a63f7a30fc001068e21042e48fd10772156c29587651d6600f477588610fca3b1c0398dd31bae180c040431f8732365a000c841068e0d0418f80010a56187c2e48fc50cbe0e646d145c98ed61d94aed400190820654000459991020f92000c841068e0c7c32c834710820d0429587670b320ee46ec8d9114220e5422f935f0001017e43b83e4800317942ad8587061600049df938b10ba017c27b88cf0f76190c37183f105d621222ccc34710820d042958eb107760e646c8431f8ed61da4092856b063e153450b83b9077617243b587650c523ac218fc56b0a561dac3b487650b2e1664314861f1e8236c443593231d6200f41dd831f1b224e342e584030abe1b147e9461f877219746e945998ad614ac3b58769024a19642cc83b90776172633b8eb0868f21043b587650c3e3dfc2b583472ce63e0a1a3c61f1efe3ddc3b58767068e196432e953f1f0d16666e98d91142e17242a643478c3e3dfc2b58f770a563b041a3886d10ee16621a3c05b0ed61da43b38db1277e0d1c8538f2f0af6162c21a8f8727623e2c32689f10ba61c5a30fcf77108214ac760814910da21dc0ca8f830cc216667528321877a0f920cac76b0eca06520a4c05b23b5010602088410ed61d940a48f83032b15c4318414980823ddc420852b028205242e88b9082934d2402088410a5605043b587690eca04942b58b930b3205247c585930a9a25744a5860112ad05262b580411eee05043b58769024a16640ca83210cba3e1c2c881490a9906560928141008215ac7bb8841068206542e8c3bd1d4916663b587690b9225442a643218642255c30f8bd68643174c2e489590a99065639186d10ed61da425e87650ece130c4a58ee10a9a114c242873880832104185852b02821dac3b487650ece04940ca80410642156c2cc856b0ba20ee45c88baf129625245d8938d0a9a21742bd85cb0b22164c2e48bad175619742fa8fdf0da61eea2e8c5990ad60c840ca809d108214ac0a081250ba21c7ca9187518ea63d5238fc7690eca1b143a88f548ba302743b58769096a1d9426184311f6257dc206966d178e254c300854d0b922f0a2ccc321032a010404e88410a56050425a8765098616642ba84310ba2160438f8fb1081a2f1c5d2860123bd1c7e9f093131dd117467d48fcb077210345d245998642156c0ca804110820c2c29581410ed61da43b28767024a1c7c2e88fa907722ebc4a5894917624e345d585f50a9a217432e857b116a3f243dd93b10b323cf47e686e5205d174638f8321108205042e883b90cc22eaa2e8c5810642156c0ca804110820c2c29581410ed61da43b28767024a1744753865b07823bac7d78baf129625245d8885d264617d42a688bf0f761664b6386d31f651c7e1908195008214ac32c85d1064221041a0852b028247447d445d18ab616042df88bf26464f84210ceeb1d4d0c860ca88410a561dac3b4876506423eb42b886290cb219dc7d4858123be100c204840d1f4a1c7c7d84321832a027442083410a5605043b58769024a1084a9185d10aea3e243918321121e10245ca89532b09243e3b587690eca3eec7db86290b8e174c4a3854c8643131c25e84b5098616041908efd1cc117460ca809d0842548c42083410a56050477c8eb5081a0e5c5ca4421832a210429581410ba24cf44878ef91d6a10345ca89532db210847e256d98ed61da43b281250ae23ab42a685c90c513be60a083bb014a2e92487c8410ba24cf40ca81410b025b641dd8ef9174a197c2068fdb121e3f4ab6cc1950ba24cf42d383410a56050475a840d07322e5299ec7690eca15d438fc74b0d8917460ca809d108214ac25a84c3086217440a0852b267a1c7c5dd848f17254cf62408b928e3f050438f8bb50ece1b6c5df4ee197621b6c5d34e9b977e1b6c5da471f8aea1dac3b2871f0c63072c318471f8ece3f1499e80508ba3100c3b287670b02477c32c874b0f5d065642081410e3e06541dd8ba2832b1c7c0a08e9b254a130c25a85d1085221041a0852b1dc206548e8c3b907322e42774c5810cc247420cac1411dd205049528eb51dc2)) (q (ReplayFast.packedGroup 6 0x4b64a1c85e68c1b11e452945d1942e0f7452645c98ff24b647b294ce8b8b0eec1dc93c28b7b4c2caae440d8ff24b64a67840d13f516c6188831709c216c421585bb8d2202749b145b186220c5cb5345a38a3616063b384ff25e9156e18a8311079d1026203840926c5155618a831109ce0f3a295c31306220e141b99266864b10341924497870e155401b938d27520efa223c5310a7618b2210c5970ad245ec9ae43bf809e0e1c03843b380aa033601a80cc8697155c2df434780e63bfa19ec2cd0c06134c3ba43218ab63baa0c5c3dd1b2105061ec83df1ba500160028bd11caa16dc6e04005800a2f3c2d98b98800b16d42dc8dbe800300147aa832102820004a168577096a130c118939f085a062a191c70308a50c86002832306423ec2191c0050ea10c861308001028250b415182b10d2208f420f818a863f5b2c3948fc0863b0b3c97e955c856f09ec9ab41959f3a3f7c21b8fbe816b1a04a1393c90d4900160a08001016a00140ca88631f35065615b800111de16f41c6819511b90ade002833c816b0014000814110c63a2c7b18005000205044318eb1006216f446e88ef2d9215ec295819507263f1405a8fd10b3a3d040bf93a2816b05040008863000a23bc2de88dd032a0e4c7e2848f0aee4e7c77280490fd602d40bf80eb1e82528477d40b580aa52c405a85531d69098628f9526800b00040a08eab03f2001400085bd11ba065447782612d921d943b38f5d0b961eba130c00502820004a16857706221dac26382b7097a12d43b28767024a169c130839d273216f446e87af032a4d5a130c8ef0001065600085770092050425a84c323c9062e2de88dc80cf07e47554005800200141c683930eca1d9c2de88dd2ca2122c3d840418ece1d943d640058be6000426384b51d1900062958141024a0014420831f00021a140ca804128d6168c033818b0a9e15d447e9331265a0e7c223848908be0984330831d0b6207cc70f431d8cc20ee42e28ef284c33dfc7e58fc91f9a0c2401b83b9271a17942c28681268628442974041832a00043428005108204940208f7f07720984189876b0ed21d9c2cd854d0cea4c32130cec31e7a0ad41558fc903d2076c63e4041832a0c7c002852b0cc20104797858302fe014c25088bd116a528c2e8824500021a14420852b02821d9c5c88bb1073e117ca2d85b11f162eb43768489174d010600281950cc2000418f88410a560ee47799323117e128479680411e9209849da831d0e4a3ce43a38f4c84c315fc2be8f4d1e8a1d1c1904195800a06541a58f8307763ac20cac84104c206547c1426180021a144208261032a3f12130c31f006e0004342800504c20e7c42081410ece15549c1885d264622d445f832317620d2c2aa832300020c7c29583471e82160c02996c32946091436e945b00a10d1e2aa8323000214ac092818b0aea3f4c0ad80510e8e3d8a191c001063e0014420852b028205fc0ca8f631e8201043a3806711fa3f4c0288fd10afe1c9432f85ba84c30004342831f108214ac0a08b91032a3f140bf93311e810006420800104c206547cd426180023dcc1308f970aaa001418f83990612210429581410ed61d943b383b91de636644f38b9110ba4c8c0bf88bf1ea63ccc02086291f3e3e742f2857d2aee125a130c31f00023dcc01b8005108214ac0a0876b0ed204942b583231f36156c1dc938d10c2232c13081b507663e742c883470a9a19644f493950eaa0e5a1d9c65d282509860008f73000a0c8c7cd83b9063e00dc295855b271a21742b5830902821dac3b4812521aa50f400c854d04c23e7c1188f52863f000418f86851cf50d1e3b587690b2215343388a2686472104b6b431f800239ec420831f032a3a2a18ec31d0e564c8c45f93b486433d2425a84c308523ce420386751bbd0c7e18f8313000a14ac0a0876b0ed204947438e8f1cee166c2a685751d260c8472f86610aa246fc99188bf0b76160c737806711f90c86392872b1d2e3a0c3a38e72863f00142958e871cee397c8df886110ee197419042618af616442c985971f3a3e8479985e50d02047c3dd404182821da43b28575254a0d1a002c841000a06547d640059eaa00047c786851f5216047d88041063e06d47bb852b02821d7c2108f3528e2019c12282611f66001447e8fae800b15fc34085550612179432d849711b622fc45e87850f062324991946d0de6183c3068121000a048c37a83b3077e1dbc3de8322884300047c786851f5216047d88041063e3ddc2aa852b0b9214c43188faf0842125a318c6851f5215542958631084322fc99184208c63160c3b587670b7619640f6864e8b931a147d48583023e155418483130a5605043b584c70ed20adc25e84b5024a4e649cf854d1f663b6c2cd8681050a4b3c7d7458182821da43b28575254a3d541a3c7532a550c7e0008f8f0d0a3ea4420852b1d4e0d1c7d6831f0b923ec218fc31f1ea90d1e3b587652c790c7e0208f770eca0f0418f8dfb0eb21a447bb84b50eca130c7d28429080e378a18fcf770aaa3bac99188bf092e3ebc1e08691096a130c18f87410eb23ecc7d284290afe101c2dd8603182d0c7e60d86030cea37da020c7250e563ecc7aa87471f4900060008ea7108201041a38001063e3ea432181950c623eb42c0830b0a5605043269173045e3d52326c5551dd6) (q (ReplayFast.packedGroup 6 0x10362068a9d13021814516497b8a8a14fc0f6865092f3146c43348ef8a8a14dc316959d11dd20ae165882a92df13ac315496b85863caa4b0c2bd2115142e26a850a92bb1e64338495985825ae24abc4d505825aca4a5c4d312951cfe39f8f8492ab0dd482f4953aa32029492f480388d20314401495192a211e4286495185864dba4a5c2c32d652526b0d88a890cf03ec43349478f3619c249bc479121f595428648fda63a5462477c9951dde258246dd3650b55142e28588cfa63a0ffa464c12f0402574a436c0a301e9219e3b3951e8aab13ac2aa4413ab5a52ec209484988e601bc07c484181f21fc442983008fd759bc06295708f931b44a5247bd8b6a49523d6c2c326351e1635a878385a608f2138c20905e609c23b7c3150622189c98b42c985924bf4773475389d210aa3a8d2ff02091d1e161908a827b09fc09e823e8e574c7428846d5814a286a339c4f32c6d19c60138a588cb70baca5e464d86ce122c3398a088c870b844d045dd8c8614322e4c2f328dd0c96192865b1371157e16f95fe8a57196c2954555862a0c44a794549858e5742295c32513e110362068a270c1625ea206c6010c0625aa1a6c58b06991026b20837307120dfc93543958a02132a1b2c36506e2418a1c0c6b307290c961928380872b0c4418b95f087030c4c188838120c241ac1b1907287030c4c188838106de0dec934438186260c44936836924f9009e1ca802706cf0c4c18a8311062e147c28e85172daa3b742654027872a009c192c52b06260c442ee4027872a0d8429f8537062619c4013837b06c60de419286d520d90c963388395004e0d8c1bd831320d5009e3388367064a009a0fbc3812959009e1ca802b00420064188802703ee0c6cab683d10be619320fbc367059e151429f85370a9215542048801121a228c795897903ee2a3a204c55506ce151429f85370a923bbc0fa8978864b05e4188851111521fe496c840d0b92533c2f389fb2aba00e42af85f307a20c9443387c9026e022cad78995027a25ac0fd84088ce30c44338831324ce49b41ca83610a7e14dc82f83750daa49ba338c39506260c44338872b24d61ce61c3905c8e5719c41888313072a49a429b83610a7e1b563aa867d0bad19c61ca836d06de0c4483183950ce20dbc1b0853f0a6e1d542eb8677062241941e88fe9077a285a338c36f062241821b3c39506260c4433883670bbb171482e836b20bd17161bb836520d10d9e1b0853f0a6e0c4c18885c520e6417c83483670bb917161b0853f0a6e0c4c36a836306f241ac2e2906c8dab0d8429f853706260c44830905d06da17148314671872a0d8429f853706260c4436a8671115214ac288837b06de0e1c93485c524d514ae1bf852a8ce30e5418892d90ce255742f983d100de252a36ac39500de2552338c39506c214fc29b83130622183c2e4852b24ce0dd493685dda73617163aa85dc8b7b16f4a6744eface23bba204c9fb0d22533c04e876d0a8a14dc18881b50c563bbc19e8a2707aa29aa202c121024620c21e1c4df078655721cac5c5072a1014277867114ce10243398a670056006405880a522d519ce27784050ce2299c05284050ce213bc53389f106260c44a478a930eaa0e62338c51f0e551936a3a955c8b631a449b144ef89de10143a889f089df10142d88a44880b17144f884df080a13bc50b83112d3913be1ca84ef115217263fc92d90bce0f04aae44ef8b8a27c426f84058a22143c30684ef0b910f16b3a88a8872b17143398a450b8a0c441e289f109be0e54202855b095e1724b4e850e8b930c4c18b84f109e628fc3268a5e872b17144f884df06260c4418b848f0b920e54454873d0a1e13bc2788453147d10162e283111eea3ddc33984df0eda1d8427692f509de143c45388a90ff24b64a6785e713f6557433883b7108a101451b45c9891e1722326c4892a950f162e282cf09be0c5418886d50c9a179c3fe87f9100221ec454890d0a1e557425385f3078a1ce4a988a53290628da326c5c513e21db429b83150a920c443a38a53142e4ddc362864d146d1d1e2e2867300fe1d1c0fc896e8e8f1db43db4739ad2628aa339c3111eee3dd433946d58daa1cae32d89f08e3f0274a6746d58a3e2912326c69724e517164f882cf09be196c2e2864d0e721c7c3a386d50e551d1e26f82cf0cb6193439c871f0e8e155239cc45f091212442478a790e72299a38fc60f0c9a196c38f87470ea6299c53189cf100a59bc08b89368ea7196c3268751891629123a3c65b0c9a1c7c22f82cf09be54bc542873987de546405287298ff62234208471f890a1204549952f14cd193632d845f09be1c7c307864c8e3f196c22f84df0e52193645487390c9a122438f472986224b64aae85f307a2285a2e2c9f10cb6137c18885c50e521cac2aa873911524b64aae85f307a217444f8865b0b8a1ca4395855509be1ce445492d92aba1fe42f3832110c221dc32c83e48e73117c3268481146d1cae32d848b0d0a286a2aaca670aaa2892394c5c513e2196c22f82cf09be0c4420688a90daa1c7c244864d144a5464400890d2b611c7ea978a528c9b193428646d58cb61244342952f14551a16271855a8ce7145c28e92f48ce339e450d465b86220c4c1cb464d89e228fa321c46908e2298a318c47908d22a12314c47108f229ba307c2cf0ff2) (ReplayFast.packedGroup 6 0x1a0436b86e50b8237246e588bd0e9a22d47ed8d49097e075c16181a5a7260bfa0d1c1950ab609ac13086290ce205740ad8229048e09243af87650ece12846e58ba11a920b0c17f884f0346304c0f58c7b034a0d6a0d1c1a306b512862c180010ebe1b742e088bd118a22d413a84bf0c7e06947d78f21006a04e445283bf058a205a114c24502ba00043b287671e0a3cd47a2811d0aae00d432f82290afa0d2c0048055117e2304799934110ee193c4528f4d036a1284a3685e51e8219ec31787b3075a141c1f044a18ece1a0436b86e51e921d346e4415d800205fc0c08f0482b719c431482610ab6065413580010eca1d9c0ad8f211e8a155c2c1805302ba528c39188b50f5e22f432c834a82b719c4314826100021d943b3857d0a36014c0ad94a310ce22d40458f29117a197c3a084a10f5e19ec78e451b8c5215f43388261032a00043b584c7096a1d947828f35006a197c1a588bf268222940da8e9f026e146c7a0422980023c1401a857d0cbe08a20adc57d00021d9c02994a3116a22f40ad886701163c9432f84b709423c72433c57d294622d445e87650ece155c1a5815d0edf196439187ae8ce318a4130855b032a09ac0008e7f1cde3a3c735865f0aae05f421c8e628c9f1d04a1f451b8cf6146c315443983b6016421c46298ab63a1c2ad819504d63f240008f191e7a05ec130803529323b0a1c0c63728d909862ad82610ce109ae3b287670cea1ebc1c087230e9a1d04135457f8002155c2a98f2484d700043b3826b23c6194c0e986290ede39ec7358e6f02fa21ca135c0010ed61d9c2cd864f03a619c4314876f1d2e39ac7318e6f0afe155c02c817d04d51dbe3b78557006a060446d88bd10ce22d425f8f3491b75b0c2e0857f1e99219e45e88c5116a09d425f83bf1d751dbe0008f051e4a3ca40bf84bf274e056a314c0011e323cf47e68ec30b1a0164743817b0c5119c63268fa91f6e0e14743464da81a0e1c1c48fa4832b065433a93fc832b19c432c855b0c9a12f43b2876709864cc41c087af0e82114c0ca8f8f1f4a3ecc21b8d9e832b130c25e84530eca1d9c6d48da71a82367ca7781950cbe3e5c21b8fb68ce3156c326865780020ad426382a3096a1d943b38da91b4e368c6a0867b26c24bec17083d318160bfc6c8956910a1193699885ad1d9d18c699982790d9118a6a3b80848bbb3854646863d1c1d17467548c748ab71d5c9f5455587ea11fc2144545814a040a29fc2ad053e08e2295c73d0bbd146e317856f079d14563b287670eaa1eba1c0c7650ece195a1b3d04d20a60db48274317ac6a0c5a0c5c015264105060a0818b1b2d0c961d683d90316368a18dc31b064a431c1dc90be864b0ef41e0926c86374a4486783bb24ed0c5e6b584651ae90c5604e92ca86271d2c450431189aa016e7368027a6da1ce2010d3c111510066295845f0042045c522801900b6151426a95030042045c52284d500320c54189805b0a8a03ec18883170ce20e04359845f090610c4732809d11521fe49658026862b0c4c0108117148a006402d854501f619c43b292f50a0618c473288a711660c5496887d3063627944c782c1271d0c6e4e48a3f29ae294a18ac021062619c40f68019022e016c45488b30ff21f4c0f9855b124214fcadc88ee86270064274867080b7251c433895d09d21eda010c02100320464295879d0c99008601080190a5611fc08c4021926628fc295801927e62914246848b06ce280c10b8a0e803319c400c8a4500421554b1689470a8a272451b84710a1a00ae16088fc803314ac28d851500324bd43b28670803300ac00c80b1004219641898311146e029475b8ed71daa3b6402d8e9880430c6c2e8895d0f6e29142e8895d0c52046418a80212cae2912010c95d00423e1446d83248ba30c6c4e48119148a135407d86710eca24b427985d109d64bd4281876f0bb924b626a8a77125a11c496587f90a8a4e42013c02700560064188831713aa27944ef87650f4a13a421889d9013a02bc73a810528a626a416589870fba25a2496c0a514ed17462e8850f0edf22a43fc951d146d1ce61608156862b17443b7831484ab080412a46d589e63b32206c47908191a1617596b48c1b027408245a385da36d218ac31506220f3c4b783d08b030b2ca8c454589e6297a29fca311dde261229bc7cb0ee914661b6873880430084522831b8a3e14aa010c4d5004214dc27985190a1d0086010831b0a8a14fc29b863513921354b2f4545942e0f644f8453f88be54d430645378042251c52f45198c6a229c968878d05c22722206c72b07fd0c6e01085550ce1008618a8311004219c427583ce8043008452285d10819008634285190a56117c010848b090a28fc51b8933139203144ac40218a56538c2068519004227c41ed8a168043289c01089ff063614fc29b83130622123427085d71d12160218dc31114d65384052831b1daa168a010c93d00560084245848529c229ac0708a7f014a031476485a28a33538c4bc852a881b15144bd94e30a56117c3c9840d0a3229144ae87b709d213ac28888a90ff224844968eef0daa4b2a496c973014a4b2a490c9691dde2702206c76710ce4bd402e9509081a1e74522892113b225a430289c0924324b44ab893d0c0a2482496c957125915164bd896f0a8a14dc2ad862c92df151429b896f0c59)))) (q (q (ReplayFast.packedGroup 6 0x1b3635995428d6f0b1cae346ad89aa137c54b87a7154919e628095c28cef005c014812b024a08ec11c86bb016119c626984668caf1cf42ec464f943e28a44de8e71145d05860b093548b8b461c8ab80eb209d10262ac80b486cb1024b2185c506ca4172326cc4d186a54bc6254633aade533a314d55b021910ae2708327264a122c260842a8c3f0b74aff46118ff254722f0c1af2951170626882df0c16156a0abc1571d2a213a1fec4690a19034e1fe80d308ad16fe3878709029116b62348e668aff52cc3ff87388afb1354736455b858653122a8c2c10ea21ce22a6c7f925b24ba229bc09d2d49146e7de94ce8a2b10b4a9c842889870b8425fc2bd09be571a25ec7f925b2533c9798772896b0b04a9b441389b202a420941cf806a05ec029873b2945071e0e381cf0571128627f865287c30db41f093a523b500de01b837b00a61f7a151c53b04f6082429e85310545126e34384190d99116e267850c887313f4438442189fa0fd419143e9916210f4a1a4019803247ea1e6c0191f310d2e00c9628868b00647ee432180321ada18fc0192bad0b2600c957e856b00647be42b180323dc2151c0191e4509ae00c870484c30064a7d425580324b12127c0190c2108a600c9506834700649e3417180321ab20a4c0190a9900b600c802c826f07ec0f981f90cb24a4c09b92af0cf24aac0a481a323d63aac93c907f21a20de40bf921d249a51ac2918171250a4adc95a87250c3d052683f92ab252644b48688387283e1f5c3ea827526464e2446291bf029249e49428eab28d647ac90e8583069504de94981fb03f244b4114907f049e47ac01a90d1077a01cc09b424f9d5649e4868837b06424ea4a0f413783764e0409b422983f607cc0fc82290cfa4aaa114d293034647ac755927920fe0de40bf8ef3243a2174a35938902924a120d1c18120fd06461b683e902910576022942e82b7056c0ae81a3097a0aac28f85ad2da2045408c415b849e05742d3815b000206740ad815d049e06440d182550ece056c0ae824f03222e843b28b9f0346117c00082a305560ac426984f30a1a229c45492d125b20984368826f16ee541473a8b9d172e1d2c241823b045109863b3815b02ba093c0c88ba109e6068c22f8765173e134c28688a725a20ad4155964d0f0e54b45b242558a3e2e62129c4d309e614da127c1a3049e1d943b381eb0cb2195a127c15d266216b20f5c51f0f65075e26b93dc8347068c0ae815b000209ac78441a383464cc40ad81d7003205742ab815b034609840f587690ed6049c12782550ae615342d082531ede3d4c21b834484ab00640ae855702b6068c1308253049e07ac09381510b4e00043b58769054612f43b382b1098608ec164856f0a9a15ec2d085c108a61d7445e8db9173a3724666938909ee05947a9849b1a2a10dc17382548593056c7b1815b02ba155c0d1826103d63d4c9f188bf268204dc751425382b63d62127c15b1eb205740ad824f03ae3d447a9825304d70604739425384a639ca130c769097a1d9c261872311d60c7a127d331034508a65b58ee7172907ae0ae81a303d64cc42d396db1f2507ae1c48371266239ea0d1c15d0c9a05740ad80010322068c32c86751e123cb41148ebe83471d943b387b302ba169c0ad8001033a1d9c0c88ba10eca2e7c15182b10f5e2df40d18b6b04761aec3488b9509ae58ca0d1c15d0b4e056c000819d0ece06445d082e10eca2e7c16187230a0e068c04e81eb049e2ddc10085e11eb23cb416482ff0aa6160c42785c125a2230c73a889b08f9093e0ae85a702b600040ce876703222e843b28b9f05560ac413787070da253bc5cb41eb8eca056c0ae81910b4e00040ce84df173d068e0ae85a702b600040ce876703222e843b28b9f05460aac25a82b1098608e45b581a30d2207ac1378b7705ce2df4124c4df298d091e26994c68453155c21c8f66832300040c88f0883d71cd431993df085506460be8f2c82bb056c739815d0cfa14540ad80011e1205740ad81eb032205e4114824704923d642ca80350cfa3dac7968053277a00642b0876b0ed21d94991934108b64e147a881b50ad206542a68f6313fa180c5024249806a3d4c79696cf2d5e01c2123c15d0cfa1d943b387490f5d08a60ad8f59070a3d520f5c67d10d2177c29587491eaa075c0f591e3070a0dec12c8f7a83d7000415882a30476131c25a84c31eb207ac12c8a3908520f34114817b26623cb2114c76517362e7ca488b910c023f4a0f5c4c3097a114c0f584b51ede3d4c21b8b971b5603bc0bd84291de23cb4031842083d7100c7b5840b080e3b4c7a8804727a1075e0008f08834700047848f6b04323b4a0cac5650cee18aa0aec15b1eb90216029808482b700043b3862902b6155c2a8857f096e3c720adc671032a156c13582610c5205740ad8229048a00043af81a303ae22fc45e9341116a4e2425f82e303d63ca401a8139114a0854100880910760a0c12780ef0eb23f020f5c0010ece1d04327871b086a4eec7878035267d075e2c187650ece075a0d1c629032a156c13582610ce205740ad82290b061d943b381a3117e075e2df876f2d85068e0f581d70c5206542ad826b04c219c40ae815b0452160c08f9341034651b20f5c26113dd075e0ca855b04d60984314867102ba056c11482470492160c3af87650ece) (ReplayFast.packedGroup 6 0x8b652a80df04da14e400b80290a961c7a0f7ca5501be09b429c80170052152c38f8a55003e19da06fca5504da007c2d881250f561e8438b857f05b61cd438389b6803f007c136864d0c19007e1368539002e00a42a5801f0d8e02bc96d875101bd007e38c801f04da14e400b80290a9604ac09280b10d8a09043d1851b01bf20ec25a8a70803f1c6408b826d03de1b4427e85410a72007c01483f50f46115c05d80df04f209742ec822d05be0b7448f883a845b09e43b382c1024e04a4092830110a2214c3fc87f1045a0274a1594cf01e63b8c4ad422d84f20b040938129024a4b6c348822d1266470c762895a8e33045c13682c10e6a0c0442887f90e322a94490873b926623aca67471984da0b04180884f022e13f438c83f51d2a250439d822b045a4b6a38cc2c1096a230449a41ef84da1dbc0f7864d8e9a1e842d8827b0f561c620f7c76f04da14e400b80290a961c7c136876f11de0b7416d82e105be07bc27e864d07ea115c48e87a30a36219c48fc93b1246257c0f6891e923b0b6c170873501b626da326c26d0a72005c014854b0256049405886c51286090428d87a30c9a2a8c21589b691df0b04180893310a21a443fc94cf013a4b6c73c8a328edf07bc1368539002e00a42a5860d107612d43b78a710d8e02bc96d483b85be0b8416d8941154a23bc4da476f89fa0b0418084b5109e214453887f907ea115c05d883b04f2036c4a08e950c522a9424e876f020a23ae34888c4907713f425a8a7107ea115c00f8029022e037a306c2c10b6209ec4da82db060216c413684350582213c42892d50ff224e435d860d123907be3a081ee8e33137c09481250e322a7c4db895f05b6260c2ad82d10be6074238cc2e10e761ce425a82d10456214496d92d914d222744b841ef83de29541368539002e00a42a587190e3f1b1c05792db0ea11c66160812b024a1ebc389851b10ce23ac180893310a21a443fc871f0481146e168822b045a4b6c28d895f12fa54bc4b8451b953254bc53441ef858215042a589250e3220ec28d8691045a295439d893315460b74215898d03de260a28dc26d124e4b6c04e851b154a0b8439c8551109e1274a464927860a213c42892d10ff224843c5892712735474538483b84da14e400b80290a961b1c05792db0ea220ec5388aa509b21542493c117127d2496136871303f60a1a3b7c2c1060224cc4298aa112b61f3439685b50f462a6a2bfc1250e2e15fa33bc2d10d3109b613689271272045c3d1867709be0b04492890d0ee61dbc16f931b2b8e267a492c2c10fa62004a9094cf0146249233bcfbd299e027433b86912c1627ea33bc9430cee0b7c49d891f12bf582c44e467789be0b04180885125b219dc98d893b2986247a3a8c75110764d8a49fc9352a5e24fa4a1c12b024a51fa49cc7a104d9249e54382c1263624720b0c27902c1247608b89408a6f1a444288537047d15fe26f8a9f298615fc34cc12b024a08ec2dd82388cef25d444e8a7a8aff0b444c1426d8afe16c42a08127003e00a42a5812b0d321c8413d8677053609b408b80e08e2f0b8416084df0e2d1cee170891c8d3315fc2d8869905821cec08b8735124e4c644a149278602213c9688e752636249a48ec2c10256049426f89331fae154239dc57f0b621a6416089af151650ec08b89388e2f24cca4b85508d33049c13d86988aff0b0408d896f12be0b842bf891d15422a0427b84b509861ce418e8933109e1564968878d29aa179437486e31f011a6639d82728aff257c17086990afe2a1a34cc95f05c2152c2a087170582049c095812509be39c449985510d221a6404e899f04820a6c08b95f492bf2a9455184df02520494215898312be4b64aae88890be625a44d3495f8582257a215c2c10856257e428952112f110ae26f81250ff24b64a6785e71dde55744fd947b111202740dd8a2f0d2229d44d3823f060a10ac13c88551416257c41385b900de06224b7c96f151626dc963884f25aa3d0c4bcc117128525be1708739109e4b444b794b3147525ce36d94ee92df2a0473a89b292d30b440e8495d85863da43b949598ff20ffa4a3c4d3283924f616d84b4926754cc180492d88f25412494c46f0dc21cba433c0fb10cd2486a8e8a7491df0bc4093812b01b63cfa475c2df05b6249a46dc4d30a19231604e92da8c1b26d4543937525b6127430648c3818622f2460d52110a21fe4a8e8a32917f11bc3f548bd88ea5ae2458d2d110e713cc3c648718ec6068431e8e5c88b711c422d48678ece0be4982483b814a028c4cd4817909e55ca3ffc301296a1cc23efd5470e711e1e1ef8a408edf24fc34c89248ebf1e3432e850e8ea31d444cd869713451d4634c869f14d91cee093801f005204ac070956701c91cd616f82e112851c1e093812b05e2036c38382768d5b0bbcade45b18b62028c4cb45b1822e1cd40148017015e1e9c2d886ad13b6272c49484df09c21e849b189e10d220bb4aa1969913a11ab608b86ad1282130c3d089428d5b0b1c16f87a10a2e147ca9086b72636213c26f86ad150e57ec53845b18f4e266c4c88925134a1384a6787f725aa59bc4cf85b12a851cd63d387a109b21cd44c88551134d1cd616395ad2b921fe44ed89410e372144a9047058e0a1c6c8b4837b22c91c6e1b4836f22cd1c16806900b06c6403a36bc47312a5)) (q (ReplayFast.packedGroup 6 0x12746d38f2b283a0f8c340887f27121bcc9c586f502a6483234ec2e10606213c968869d1b421cd642b887d109e4b4417084f309a61d7c785469d98f21b546e146718586369a327c0cf08b2172c2e3853b0a6207b497d862b1b4e0b8418188550f9e214496c81ed0b963cac60585cb0b2615ec2d38603067a1dc402886630cd20f8c340863710fe27ac4f786710f760bbc151869d199511662e58d40819f172c6a080cf08b2172c6d385910b261e847c285cb162a252c6d044598b9636a2067c5cb1a82172c6d385cb019e1e846d440cf8b9636a42e58da10b2616447c282c30b96171c2ca84d302822c5416f86cf0e6a3c2c22f92c90be602ec22c93ad1b3e1e5c06782f30c9d1a2e2e685cb172519c632785cb0b8e164c2c885950eaa1a2c3d387991b4236a418284f3109e215c96a92d110fa39d46cf87870ce22c523c3c50308a60fd422d8d9c8d17369c34582db05860c0c427885125a21fe458a8f850f6636a473a8d9f064a54746ce46dd822e2c7a345c305109e4b547a186719b3e11641ab80bb2b3e36a2327c5cb1a1d17069dc81388b7f164c39e85d68adb15b42f48148802f005c3274599802e16fa151c0170545006600b80188697005c1a5454b802e1a2a190c017064105d600b8174863f005c18f42c9802e0b2215ac01705690ac600b82b084d7005c1354261802e098212ac01704a9093e00b824e8453005c114422d802e22ea0b8c01702e1052600b8148805b005c0164129838e052a024c049122d049e2ab893e824b1bfc7c2401f88f24de200bc01703f6007c4a7411ba08e0604910401f802e19ec00b867d003e049c09280b9a06a02e490f817b210502e60c0817d2089007e00f80170f5208b408c401f802e17cc0fc80b9003e145c9d681290236295450985c112d9046e00b81f90a96259a05cc125002e19f409391b30cea07ec05c892f022e24d205cc125002e19f409391b30cea07cc3cf87ab0eb240c44c489c5060a214496c884f25a2005c0fc897f0be6196408d891b14aa25b45208a5b128e17f4304860b017213ccac5864129aa1a0423b946d0b31007e00f80170f56503a00fc9c50ce2007c3d84671802e19f40928127138a0c1452a885710fa46cc33a81fb0f4619c4a0d82868ce3290452786711475152e4ed860b137904a654a89770c16288a05cc127024a022c05c81bb212a432c0ed90b281734a8490a81db224d005e52489c5002e04a400f8a41125e0b7c05c4017802e04a43ce81188a734dd496b92c68253005c094853910ce0b4c4cb854189aa577a094c1290a73045c520412994aa005c269812912da04ae30188c08253134c17c80fb0ece150429c854b02560f34aef899681730b04181892f14aa13d40c980b914661354b56809d125e284c4ab86cf0f0e117cac789ec802f296c4e280172b9a24e40948a4109e60b04ac541298c7a29044c482c102521b7249cc7a7003d1b7627982e102360c0c4278851123624bc96a92d10ff21354b5692c92aca3b3449c81068d5b1accac1401794b62714ae682e1002e18f4527898903da25b415f82ff109e1ab4094c12702523d1a356d2d1024e04a4497878b0dba1ab44d54017ab9a150429c81290256293c4a181f50bb2253c2da8fc70f5e005c2d84943938a0b844b682bf0f6a0c0c42792d129d2045c49741df8342077a4a0c0730aba15fa49fc0730afd24ee300831c9273023c01c800e926b1ec4acd8286845b1d940fd81270252049433e87a5045a46ca493c2d12385249613182f692470fd423f845692433aac022842e8db713ac3bf43458db652cc23795ec84cf050c1a2426584ce099415c491f811e015c3dc400f80ae01cc007491d8aee4e7a3e3c7c70101232e46588e2922f08c4a2140e5802a004407248efa82a0a122b5c5910ad6065ca40408983b602249f7882e91830b34b058774907713ccac540df81be0ffa3b7c4f117691d4616093788e6b0b0caad471f8582213c42892d50ff24b2407681048e3345640759050884f189c450842707a110863bc83d0838f00040e34325891a10820a0c3250281151626c854482bb00040ae437981f6513a0fbc37903ed19ae33595f88d9b13a4366443988fe10e2069c50301a51556270855484e309ec138471789d65a32021c56300851c1e10c96b08d8f185c7b642c5800239aa0dfc2c5037d1b1616792e882ab047c0aa4699ac2a599233bc2af2c4d19560e5963a84430004110464f8a020bdc2f085be8c9b083c347460d89a62ef22d8c7652bb915fe01d9381270900de2b180368a8f1374b3b45378caa53aa28dc2012bc910ae27994fc85570b04b56422d85120a1c1698f4a80530bbc13b4017853604a409281d103ea0b6415582a9045a10ac28b851d002e2712012d10702f643ea00bc5470a8214e4093801700520494012801f0c4e1de43ce87a70756253c2ec84cb058246cc181828910a2250c3fc809d016209741fa864e8857271449785f305b22924520842b1e162952215c4f50c4e284cb2a8e9084db40f40be906c84bb0b0426e8104845b07b417c82d9022e27141608303109e4b4452d898914921b5452041ef922e53a206fc7f9115216b200fc51f04da007c06f8a5503de08b4093812b024a1c5c34c825d053609bc3898aa30856260a12ec1250e2e09744b189b712be1e8c4d8425d85820b6c84585371265) (q (ReplayFast.packedGroup 6 0x215c43e85ad147a14a4391852d10ba215c43e85ad125614943c1840310a21fe426a8ef725b227ec35288df0de61bc43f4830d061e213c3b088451262003400486ff0906021c897850922511b163c1885710fa214496c87f910ba16b44e987990f3e27743b886c509ce26fa3c1c8510ff21e643c182cf126654644e64933901628d23c1c9dd101629ca1c5c4f114790c2e42e8309061616cc1ef8783071524c6084824b84960462497c6bb2b0524ae4e3885d061e0c34a8588510e71248e1af85aa8df31c0c37c814890172174238880a92370274366491785e61c2c3cb48ef87f64782475c6751f091c9e393877291c3140c44948d7835606a4959451ba5ee146a033c067236523062348a3c9177166c32848b7864e2266b5183ce912b140417c889384c20452441c481085921d650a8a352b0627ba42ec24b14851e1e3b283f50d664dac24195ba8f07144443a88aa8e770c3c186850d0e76229c14788448e770c3c1869379052a50222e6c27b0b9912b60a982508497092c4e3443f874a0522125c4ad087e092c39d8787022e24ac16f878305820c044fc884f10a213f41fa88631d2a21745034863a5b21fe4a6788eb13f521763ce8a0c8f0f092c21f89f5095a1c8c44188928e77092c21f845f112612b4125843f08fe27e43c188628497217416f84ad0e460b0423d824b101628f451a84fd08fe1e1c1808a5d10a21e743fc873b14ad1d7e27e8922895b12b4528472b8d822282256c7a1095a045c4a287a7154e1cac3af44ad822e24c425687a714ad12b627d84df0959224e40589f48677090c1ac853100220cea447c4dd0d6d220e2398475140121be19c83370022598a433ca8d0f322a0a125c4f904964da4b374863822e24aa3ddc7bb11ed10fe21f885d822e24c2210c3270842560a421c19b073d202e184830f0e53136405287292a390a361469462900f58fc3ddc61110a11dd61049448894b0c9c25286912d464dda20ac34908291d0e34887750be63cc221fc7430f3a29744e385170e861e9c21f878785da29447388739147a213c25a8e9507ea28d23c1c4f92cde11bc403889504951d0e52b87430e561d0c3b0830f061a137c167884510861fdc4278901100a533ca8c8773013a1a443c180c52a42273496d89d28f07567c08682df13c51d0e3b0830f061a1e8c3d084df059e271c3a182df087e13e43c18a35059e24cc180831d0d2221442f987f91e62533c04e92db14fa18045104783aa5e29423afc4df0ebd1dc638e89d68ebf0b0c3b0830f061a1d0e422884f2a411cae27d8a5c8e3b1804aae44d786120c3c34b84d7273a1a8a256c761061e0c3425687d32c7d10fe22f8309061e1cac1a4871d09b210fa38ec48509161cac1a4871d08be13e41258899101659bc4e6471d94c2136438e472b8916121422f88930e56127412584d914c11cae24584850e5613e451e472b9126117c1258a610e3a223c400951d13a51c7622f8309061e10fe052841084970c3c18580c5087d073e12581ce8deb11e46b1469d8d221cca345c4792cad0696170876303420afc0d2464fac5637fa2e6c2090f05171e15e80a3282112962739363013a4cd222cc6130291075e2388ee703ae242c252887d08b5102633388d729d10e06272877e854339e4142c4710e550536a1686bb286d02d634585cb0b9a164c2cb85910af61c8c3aa87570e92193c18580b5029a493c8fc925122b2493408f8681050a48ac1508670850b0a148ee885c854350b44319437042a492c20185590bca3e020a6c0b50e921d5c0a6916101e241620a6c0b50c9e1d5c34585cb0b9a164c2cb8723029a0a848a49163201201840bd9143285a218ca1b821522ba100c20442a1829a02d432787570b26165c8a4806122a6458c8049427282a3b7a0a6c64f029a0184391857b08160c2c3a487570d16172c2e685c70b2616441508459086e1a04a13886b10de03c444d888308fa0e04378850720521e0445b8eab11421eca22cc5910b261d5c345926308b21d0a150c06101e2416c82588ef284d05363ab859701e240e2067c2092c3d02d6327830b0e921d5c3aa85930b2e16442bd8723016a47fc067920323f2480481c91ab086e0a82067c5910b2e1d5c05a91ff0b9a1a7205ac64f0e921d5c3aa868b0b9a164c2c885310af61c8c37a9147029a02d40679262829b1d5c3aa8591019e493205ac64f0e4615ec29885910b26173434587550eae1d2437a9147029a1c7405a925d24c2197492240b58c9e0184a13886b11c208543ab85cb0b221c8c34096c5019e496c9178559286e100c05a46f580c20c2c3388743284e10dc435886f11060e048e391c90d021bc431e86f48e87416c0bd91ca8deb01841859427086e21ac43788830702471c850834721dd0e0608f817b20ae4164340856107021bc2338d05102f64702150c6810e8604742b0886b10de51b444182a0829b01140a6464f8b2a165c3ab91f50ce2165434587570c9e17342c8923902f646f434ec045019e50f2338c5950eae4132327c7570b2e16548fa85950b22172c34587550eae48e43a4904d246648ec8aa817b081646f422c842f1b3911662e68eab019f172c2e381ed019e1e642e840cf8d16172c2cb85910b2a15ec39185a7019e1164327867105c20c0c427885110aa4b4496c87cf0d3a141c63a82e10c7a3b34a2987890cce) (ReplayFast.packedGroup 6 0x27b60fc84d693d711e4b0244d78a0e1eda206c40d1056140c4f58c7d09ae13546ec89ef1829135e16e84d509ad27ae206882b13d613444f689e693df0afcb2c49ed89a2187c4e18c2a93d71344206882b0a0626b426b89e68057339c66d84f30056116a4f3cc97138713cc013850e89af270c35b84d709e6339c4cc89e38556029470549c38d16389c27984d6881b1e6441589d70f3220ac20689c30d16324a4e1c68b0c3e309a206c7990eca20ac0fc89c319260b04206969318a222cc4f187d313560c024e1c4d10f32141c16e868b05821adc67183030556215c052887d1c0e144422f897690b70fd407d8395088e17a4328862d1f0a546c22585aa905720acb0789e70e4631946a589c31aca27a46b384f305d63c3442d850f054218fc32088a90ff24b6477b89fb2aba156434088d893d30b3c3cf8d611e5618040c982a11216129c6ad83070786120ca678ef706320274a878cc293cf20ac6a586f51aca13bc28882cf17f622a496c8f2b13cb07e46b0482b9056352a4f1c2f90a0603ec06d941b0e260824975859d131d20ae632882b0f4a20ac3cc84d11ac21a146b3482b98ca20ac41b84d113b120ae3cd8d631ac21bd4b49882b115a22ac5fd87cf0f9a278c33386351f0a1b4439849e38b6a07d45c049e1857e4e3a4b6c4d312d9277e6248601189927766328d6713b718f46b049d99ac6359c68086f52a09275e3458dd487530ea4b3344518a060d3c226845109963e142f6865093ab564c2ec49d3a4f610c24e8d42d0ea51c0e1a785cb0e05196e31e865a939f155c1d947038e0616920e7c58d039d273603b826703a1272e3be861525650e563b383948ea70fd43a949c98a02506a4e3c3fb138d05de0bb8454938f1c34326499b9336339a4e2c4b1095e0c8a4e0c08b209e05ec8fb46718ce247e2203d1bb080e19c40bd96a8880f48048fc840723e526fe045923f02fa47da4ded45108a5025607e8094937345ac83980eb232d0df61c4837d20bd26de23c8d8c936b35b473c8d88878b0f1422d49b38d6a1e14ad0937a92ef0fd43db87b50d82567427485010c2a188c214842d0b3246a422988ef12ed1a662cf859307390cde19b85730d311b0e361897a93630fd422980652805266624194cb07ea56744cc8939069e0c8a4d7c2e105b62c0a134c26905f526b617082dd192d26ae16d82dd18b126a6a8c8e04934f02946f249a589d60d2a4d1c09d2b210fa62c583e8933f0ad400b45bbab0616ecac8499b9c525724705499989060fd427482d50d661b349b588a123e125f624195e709061c0c4be499786660f424cac0fd2ae9135e16084d6834f1d9c3ca93ab0572069c9f845c18d0217024c9c7970b6216740d3865081bb037406a802c8eeb09ec3ba4991855a3c6a4c7c20904ed26363128617029125e64bc802c93131c543868cea930f1ad44504985844e16c2112c001044925569cd81f712aa499a4c1c287047d260617082eb18ad068e06c8261034601da0ebc5cb0b9e0522053c0a703ad25fea8986c692fb0fd419086f912f70cc4b4f497983464c0a4bbc34f029125d61fd868e92e3358ca0b8d0092df11e42388e0692db0b0cb2c496982a609324b3c7f90a89258e2388e3292b711c471649579c5e55ec724402982d200a24a7cfbd2a39252e26c86b6928b11e418849438da2094249cc6230c2a052249ac5a10e41150ea3289148a6b14d42a149339b3e16dc5da47cb8f9630821d1c3a30a5d1f0e3e1852e9263070c0e482b892570674490c749047d247e2c08e308daf0b0436b48df97e250ec56548d98d4a239442348cb85c20b7c5a648c19ef24baa004c009123d003e004800e82ab00240aa47b980121ee2297c0090a5d2226004946c908f002442347c380121f0a3dfc0090f7d21d60d482c890cf0b7c16e8ade90bb0294b4d480b987213bc6f547e9893259823e5cbb5025e33723c1d41311961a923a1c7430ee51dc641381868e77082473e45d38ba6364a39ac5b50cd11bceaca802c8de322749729572881f0b4c2f98779081d1b1617092cd1d9914b6428874684e70a2413945298f962222284c73526a5135e16e937080af015c04187f925b2002416784df299e041c795808f007251520a3c14725762482207c241025a569a1c5c7352c7d0c3e4a48e90861b0a6c89a430b8c7a0c262da8662852b0b0c46c424b865653fa006c4e706664cd2004c00d10ba11e40048a50801b0024528830910ba1354187830d001a50243b08295051e4de44ee400d86120e2c125885d09aa003452b89c7059e135c51a8529135a422c16d885110ae3c2c4ae96770ff24b6443e85f30d22533c288809d287228541ea935906660e9c44a430990ba0c244e382c1081e0c2c296800d101614a443a89ad07ba1422296c9c710ba135439d440f87161e6c525430990ba1354184830f0d2214b428688a90692103c36289cd0d823a044c946c590ba135439d852d938e202c362852d00191b1642e84d505b628d436086b7133114b64d685298716092c292c0db0b551426b5d8510871724ac52e4009925629740048a351016271a004c79914ae0024125838b0cf2036c4e3874713590e2e3cc8a570ec2217426a830f061a00344609408801b0e2c42e400990a21fe442e86c5259602743c1885710fa1c8c2d68009001a1b3452b400d9256219c544400990ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7b4268842b1b1630245018605061e01fc1e387fc8857031c0f684d109e6143c45487f913f9103650693f3018e20dc2068a0f08560f740aa8a1f2bfe312250fd5ff128a3112206c4d103da10341ee8d071b0e24b46c548b789de34b2142c93d2c2222dc1428d34927b2fdc49e8c348857134421582bf143e288469e807f05b659da50fc2bf09a25962215c9c318962fdc1608a1e881b103423c89b708565872511c4f305c2007a510c47913d6144416d88a90ff222da50fc2db13d50a4e15f95ff0526070250dcacd0c162d4250bc2e12ae5285661486011849284e17793b6942307c455e416182c2568a507c1ed018d28360f980c694133bbc3fc88a92d25087641a8829037e0872503c60b1cb50706777807f0381276622d931d0b01271631e8a0690f70d3c4e243c790f60f1a4d7c4f31679264623b8b1492ef155c1ba83b292a316749a749438c02181456848b79dde2fda0bbc17708a5216e2388e3e8f7f139c45b403782f600da094c571025108d622485aa844b08d4112471f85a2264236fc3bd0dbd15ce16f89ae82c30bbc0b042a385de0a8a24dc57309351536167854c8c530b7c31446df8aba5b02367c2c1003d19e65958945165d144e16e82df15b10f9616e82df15c90f6616e82e105be2ba20d3c2dd05be2b8a0aac2db1a51031e0aa83d9018e364423b89d9034e05043cf8dd907ca5adc6eb43e582aa069c06387a5028105561ec80c713b231f416e81a7028237540aa8b2109ea144c1f28dd682ab0f644ec8dd5018e364423b8c7d05ba069c0a086791bae134c16196b71e160c046ec884f10a2149441688390ff24b6468b941d0ab21a4c0fc8c152cee533c0d085fd00f201ec04f815503ba18d42d58f850176250a33cc3d91baa069c063814113b20f963cd83e48a27134c4a843d993b2069c1ec80c718ea05042898da713e219e2296c60f0a5919e60fc8c0a8a27069c06381410f4a27640d383d9018e31d416e85131b4e3c2c320c3bd0a8d144e0d383d9018e36940d383d9018e05044ec879b128a36a21f2c9451bb1034e367871f0609031e9f9885b0a2627640d380c709120d840698a0918fa28446eb8dd909a60b0c28484f307ca5adc44084711b9a0fd4a8b8d170e8e2574ac58f0b109e1564320863f25a22224372965c81a731f46eb82dd26a621443fc84d30f3e374ca618c15298e1a4424486ff01a60aac73c809d1b9a10bcb308679065e068a063c51313b2031c50484d5058237546ec84f3003d031e42d851306c227640d385071baa31f45088dd705ba134c1618f0b0602213c428852510721fe496c8d17283a1a4c34a96772596028404f87b70cb207e41f28c15110201e42fe88890f7e055436f80c704a1216e28989d910b61e6463e8dd9058213cc36287a51ba5216e28989d90a0e375463e894505ba135435b84b51bb2333c6e6879b2b3a13a4240897710b5282616e82e1191126b623c89a985ba1d4626a87508a27144c0d389d9141a0f7426889a90f3e26b4507860f10a21d1cb1f8a090eea34ba507cc950c3e2852506c513034e27645068a17135a140c5098481141e3894713860f09e6244c42894d50e8e1b4469580db2805283e160847906220c045078e28942f285c29289aa942f1344aff9677077a0c7450ac1f91851284e16084b506023824507c60f10a128361ee89a999223884160860f05ba113a289c513034e27641ee87a51351282635b8ce693531e644d684d10a063244160861f0d6e4e3c6128ce110a226643fc89a88a27069c4ec8a09135a13442898a0d141e016c23c8c930c3e1adc613964719c5283e4b7805a941b26b42688c97096a187c35b8e0b1856591c673451387ba144c4a28e229413069c4ec879b09a20f742838c910c3e0b7425a8c250d6e3814670848112ed27fe051969a93b3069c50289d91a96359427789fe93b34fcc4ec8d4a940f11e4a5e49d99412281c26887a5106e2762505c3dd1ac128263cd8a07834e28166b083dd1a95280e7778c08940311c46ad49ff83f22fea4feceef17f527e63458ce293eb023c00749f185ba58024f7c6011e150eae0d481ab0755069e28381a7023127b627a8b0692db09042f98f1e918330242778d5890570294155440d89aa144445388a925a21fe4b0e840d1ab2541467f440d9dde2fb4a0b8c08852b58bc6b941a7881a20ac14a81a71bb225b46eb41a7852a31f414a840d10560b740d38c151bae134c4eb94c30f3e374a0d3c295081a20ac16e82f90ece140c07d84d51bae0b0435b82a113d6333c6e68dd505a20fd40fc86ff024a1aec24184530b36069ca3088c1132207d43ae8259085d279e15f908a852b20ac20682948ccb11c4b5e4295852a19944f6861f185625b46144665852a13444f382dd09a20b0433289ef0a1e13cc18e860103f2388a4f7c2c126dd199671484f326e10a56332829513db2f842778c94852b0b0416e89eb13da1e7c09286350c3e30a414a8c2493db309c2778e248ccb199464a852513560c740fc8601192119964f681250c6a1e7c16e84d105821adc9c7885110aa215c3fc92d90f9e21f4965951d0a22117c078866519ca0a546704665824a1bfc3cf82f90ece140c07d86651c423814af183f50be6114c2cd88c1209d199609286350dfe1e7c17c87670a0603ec14a86650cce38242f985a707ea4d5c229859b1181) (ReplayFast.packedGroup 6 0x56743118615063e50040a48a05049a53349aa94a502da4f6a126d59d0be61b0410482d104f2202c120809d049a2c3c5868735155d202e0e5959c8e4f2c243938c66847307e4268846909e2143445492d9114e082416887670a0e202c7a58875035208e41a487f9051e225c6b842398412211c11c827b0f6d225e96c87f92849202e268880b0e3a31b43938b0c908f02b442348758ece0b447a581a90286211e16485aa901731c43938b108787082416882f303f235dc1ee81931af61e640118d790a224fcc07d850527560f0c2fd8b85094f3bd4114871102ca4d521e1c2f304f217ec5c2419387ba1c7416782a10c02242c0c98d69060e21f425394cf2d2614441e1809d1af2117c18c950e8a8b009c6ae880b19850a3e1f795190a8a0294147480b89a213c423487c1919e14322fdc8ab0f9a22b43e785b526024f9cb0141ad835a284a083c3d92d11033e08380cf004e17ea3b9c20905e203ec2d881a905a24eac45145fb9c2a1736268850b89e211a44874107819e142c083444f813e0c563e08846820f0c540678027020e13cc2e6885110ae1fe443e8e910bf613442e6885710fa39b423c88510ff2113c77787a5187117361709573258e2fc2083c107019e009c2e646078342103a2fdceef186d173617084d10b9a1ce442888570ff221f473695ff259659fc04e830e8b9b1ce4428844fa5b21dca18ac0cf004e0c5428581f909e6113c42b887d1d22383a227c4d1089e0f7434281ed258e3172227d2c71a6d0c562278107019e07e4283830510a21fe43da8315061d113e067802703f2134422784f309a21ce4428885710fa143c748860f1c99104643a8f14820f033c01381070822142e268844f88d2016a208ccdd05c213cc26882bd2b724de442b846910fa3a4470787a509a213cc15e82e126f211a45118e10820f033c2688027020e11a473688b30fa656e467284d105c25a5a1f9c2bd025e569c14b821a820f134417086b70582041c1708cf10c1e113a083c2c109e6134448c850f2c9e22a445985850ff24b643e995b9133a33c412e9519020e55744fd809f076e17ec303868107e50c3e35a85cc851f1044147954e852b1bb444b424d88d256fa067c0cf004e141c40595011afa362c08c85ad08d20f7418788a7115222ac2858c0910724b643f88cc90e3a363c4608d0d0196200c0f686b51a1a0b4463982e303ea2e3c14a815326d6093407a81cb28b923063b282d101f60bc41048f4b275606a440188a384f61ad49d095a104d60b24a52480b819e009c40584d109e611a428688a90ff23bbc45181ed17f5228e2688d6107ba1a14632480b89e613446bb83dd0d0a0c3c63481ed17fd200e28387b48ee730844518e128c3b35944518bfa819f07cc067428b85da200a067c28b0f4a009c0678d7d0b5a22a43fc81f91405033e013828b019e119c2d688a725a239d46804467804e3572067c4d108ce35f46c785ad059e230445487f925b23bdca67877319920274348827b019d119e39184d11aba16b423488a90ff24b6477b8eef03f2301cae5896517be118412987732c9a17ec30386e30dd22362145c46709a2009ca8080230a1a229c45492d10ff20d2477b8d630516280c6648d7d0c3a56746b983ef014a54642a28411051e0ed4a04428b9dde134477b8d5d28fa52cc5ef8c4f05161874ace951918cd119e01381f909a2202c4e189d708ce22a43fc8a0293af394c2778c3c938711e426884f30a1a229c45492d10ff23bbc5ff947d17bd202e40585ad11521fe4b0e480b9016394249ec4f11c291c9e1748802850b0b0c17096b72c7e216442892d125b21c9cb2e414187be1442063c2e105be2cba013c0c727e60bd4a9e88370a0624f45068141050a135401389c30f32348416d84b50d6e379466c899913cd270e41b81ed1ba6270c16d8d16938713544e14027927a4fcc06382f52a7a28340a0828509e607b44eb89e7004e116c6e649d785c213546e989c39bae530c60a43f38a5e0fcca8540d385821354069493d850a352a45bcef71981220e6ac8bf91a9a13cc4ec485b92b2244a0a0c4d5018e0a149f98a0d106e216c50788b7060a21443fc8d1705b612d477b92cb013a0a146e689d7199e0fd427481410d82220a45bc76505ea54f405d850301f635545fc847905961354b5c8d4d07ea13a426588b70ff222a45028510916f13a45fc82cb1dee0414660809d0d8256744e1843090b7031c506828503da352c60a8dd312be375a33cc679160921162da81848ffb3bdc57646659dee335a296c60505250a1614293f3018e07cc41b83dd1a52282c16d95ff03da3092215c6051b110a16506828527e6031c41b842b0a5a1e640f6866505b657fc50a8f0b1851199645b8bee8a5b10ac9f98837141e14b434596111a5514b63458c26885714b42158a091ac514b6142879909a227a46b2442b941e2fea206c3ed10890f1e2798d66850b4fcc06382f5106e54f405d8a0d081a0f1c0f6828507ba055421589e70a5a24f471f885b057e5ae2296c4d12bfe2fcc61882c10cc910ae1ee95ff188e14b45f94285818e4fcc50683c703da103417a953d106e10ac3fe828513cf1d9428180fb07ea120c27486b3099614542149695138715bc2f4862c8ffb1ff477784ef0ff234fc42889e68ffb277c5fb9687189910ae26889c2878f283450580c7141a)) (q (ReplayFast.packedGroup 6 0x33c3a389bb08c2179ca67955d13f602842ac879f1aa616bc30185f503da07d46318b7f038e12b2146c0cf051e151426a814511661f4c1828cfe80c3033c0138dcf0b1e032c26a814511661f4c45587cd0fe222a496c88a7112220e423484f101ea03dc01985d312520a343708d571376110cb0182512aba1a4c34a80608ba7174c6aa458f819e0a3c26a80271b9e13c467f89371a3d01862c7806106ea05fc03892f10fae17d444445d385b61d422b8c0cb018a2bf224fc4d32bc50b9e43e8144851f00840678027093e4fcc17385710b5a22cc3e9830511521fe426a879b0ece0b4c7a58209051e2fe41658581020a353404e959d0d8217ac9f4862c851f1e6c6a987991aaa141407d82f3051e2dfc50285fa8ae31d9c1698f4b033e08246a78305129e21446ed87f91052567436092cb013a103c120887518310b9e24f8021019e009c3cc84d51b9e13c40a288a90ff20b9c45b452981460294668449f89aa009c06780211b9e051445987d327e60f742b8852911524b6424f96550b5f354c19e8bf88ae3135401380cf0042373c278879f0ae237ec49b8d568ae30f7401093f309aa009c0678dcf028a22cc3e988a909e2127c2b889370f3e306c4f081f3190915c60678d4a893f082443a82d1112d0f7626a8027019e373c0a288a90ff23bdc45987d3060a3302173c9370cc90a563808f850b92167410480fb05e61d9c9754021819e00840138def07ba35620e3c6e70dde16ba010c021019e009c6e7805b019e345a02dc46909e60b9c3768295093e2682010c5450ae211a402d87650372033c01080fb05e2174c16982091e9609ec3b981c7110613544d987c90c85174e06784d5028a22a445987f90fa622dcadc8cce8043174c187809d09aa0a2c0a280211609174e26a828b160a152457645718372200a2a2c0cf004e373a0e3d59d0d8217ac11d81c72675142e27486c12b451346a26858080b7135401380cf037213442858145114e4b4473a88b30fa622a4234852900b633fc1c58d1c8a530c146ab405ba5b21fe407d805b0daa0cf41c588b718c62fe410487dd05a2000444b405b80b6354a285cde91bda0e2c6a744d189aa06e406784d1051605145948b2d114e22a496887f925b239d43fe889d15fa2b1c16884a70cf113460678027164a034c6a7446789e61fdc3fc880125a222a448694e92b66143a14ace7501960a5215bc4790a5106e626a8027019e06e415b87650582034c2338469028a22a445987f910521f4c9658ef7211602741888b2f19b2269c69082d32b3a591c36082091e9617cc60e95550481119e6f789450f4a37aa208c4692d6d0ade160850b143a37bc6f684f305c2251426183c5056e34643a3895d2b160c7442785590bca4b44b2e86e50dd6236215bc9451bd6130c66984f3078a376c35d82e101a62c940c98c19102e4b44b2e86d10ce6117c23b85d3056d06e626a85450f4a119c0a288a925b21fe445392d1116615142348411019e15c410a89bb1ab2355c73a82cf299e179caae89fb19fe027c2ac869103262fe40dc85fd09a217363b182eb2c9a212c37186e9062915c6233814511521fe406788b68a8b033c2338145114e4b446ac8d5528fa13460f98c628823119c06784d508222c12253c27b0e7510460a288a725aa168c6ac43fda5ce10c21e1c0a32add08e69d9823e83270b4407d82f104f60824a6695a104764eac9d0822504d610420a2c4f107f9033e0c980cf0f32051411c8193004e033c1ee8c211dde1fe44548e1108f21e6c1e143ddacaa16b218fc4f1003d064e0a28239004e17340c9428f85aa0c7a11cc0cf004e051414785cd04710a3616d828d211508e63cc81f904720f7218fc20927560c7a1eec68b1c210a3e0a280270b9a0a3a1a4c2dd2d110a3e0fc81ed1c26323470782dd13dd05160a280cf004e15149f98d5d051e1344278846912921432147c4a709a213c4234850d11561fc4454834910f21fe44538891051e2ff43cc86c109d25674b0e879b0be6300c1ee857117da032c95f86e1013a110425583ed13a515c63cd8c032b3a1b04169850505f21d9c1048f4b0bd618b42b8823b04f217ec5ae44a789a213c4234850d11524b6430e4193984213bc709416d85c625a20a2c16d0a8a033c268802727e607e40a28799032613c4234850d115222ac96c87f1094e032c0f681f511a61c9c07b880b114522b60e1853e9147281491e8755108f47dc0bf923e90170be407d82210e6b1d643ab90308e4f2e3438e8b88894f341c38e8d0a828b07e406793f30a0a0be416884d1004e141c01181ed03ea234c143880b09e2143445388ab094e20e43f887cd01961edc2d580e5028a2d8c5c582e312521cd407a414583ea03d404e81450e4e46ca0a2c1450396567424a833f0635202e6bb8d79170a0f742fd96928e6b518c04e86911e2d129e6838d09094e2dd20c9cd77032635ea393d49b13a90f0e288823987ba383a0b6c0cf0ece141c2a2820902da0de408c416d8a8a033c01383c309a211a4278850d11520d243fc88a704120b4406782f30ece07e411c879902da03ec2828f4b10ea4eac0d4824d063e0a3c6b68d6f1706129e1ee85fa863f08241798279094d093610486c1108e09020b6c0cf04721e640fc84d108d213c428688ab0fe222b43e788a906921fe445382d105e6009c14787270d82) (q (ReplayFast.packedGroup 6 0xb842258cf7187e1adcaff84d91be638d430d93ad26b20f441d3833305920452225c2c102320b84180884f25a252cc41b8e0c888f07ec00d442396de08045bd43fda9fe01941cb4045808a06748d98b8687e7323c0a98bb6876b32c469d815317a90d1605f926503d10876a9d96530569086e2da834482c31acc080c48307ea1452064c48f0f7d01e642485b707b6539c3f9401b8036357a035c2db057e202a00dce1718460b041da811901f601ac00d95c11ba213ac03c82d32ae621443fc951d0192140c70187870f6903266938e0d0d4e387203dcf27013a040203cd5c12ae6214410d8d268037046400d806b01f60b041da85050b5602ec03d80c9060a213c428885310721fe441487f10f9a5474693801705a61e642d580bb00f238d4724959d0d82184c0b086431b8203dc03781f117a101e600b84eb00f238320b0c71709d616ac05d850505ea03ec3b283270202027432484311f0a13041af854b29360e62080c0f508be1efa03cc92900f20582064c7990b5602ec080829105b632f469c869b060a1fd406441018f3216ac05d82fd10a2214c3fc81010fe25474064821b9096337a064ccbd1a6221b422f847b07e6344a03dc2c10eca346c16d881705fa213c428885310721fe441487f12a3a3774274959d0d821e646f980791bce0fd426585e90c5a546c2b7845f07f901e616d9463052e01e200dc06b0582006c7dc9573109e323c70e88711a4d006e03d811900d6032400d82f90a0a03ec3b2821b036f4d2c1d381b711c1086e7dc8205896a380a101c6c12b05006e160801b0b5506de27586c1015a0ccc994401b8f320be407d8e1900363ee425a82fd10a61f343f888511052213c41c82d309d61d940db959d0c2606cc15c81ff1c1a3ee4a318d26836f3ee46988c9b1c56068403c892902c31a44b0640c98f3201ec0358fb902320b0417e88510202032427587650b56337c05d8fb905fa21443fc951d10a61fc407d80a310da06dc22f847b0402344c698832708a20e5a064d5790191040669c884b19ed03267dc82fd109e20e43ed407b823214140358fb901f60b041da87651a36320c0d0881713c2213c428885310721fe441487f12a3a16ac6ee84e92b3a1e642238df300f2379c1fa84cb28c217a47c2862d0896546a03cd2bf28c602740ff840e80d704641da8dd109d6108c37582f101f601ac16982090ffa512c31081610f6901ae1608119076a374421186eb03e20c1466f80a310a220d4035829105c257cc10d406b99be20dc70680a310a206dc1018205052e1fe477b84a3080a040403c807b093a3874ac581f10c7618dc5db806b043a032443c488383c600623eec4eb2c1a269435f864b00311bae18288510ff254742d580d701a213ac70187c90e75190e2368642884704641da8dd109d6108c17880fb05821d9464782dd2ae621443fc88290dd6547416982090ffa17cc70186c10f6a09ecab046eb8846337c64782dd05821adc24e86ea8847046428283b51ba20b042118747060a0b4c3b284eb0a0a03ec8e18fc3099616ac06d80d10802567417885f30d82082442888292ac209e40fe464388de3702211c79908460b746568c53060a214c29287f1194a171e237957910d9108e41b8cdf0f320bf442887f92a3a214c3f885c71c92190c2d580bb01ae21b422f87dd0845171eabc886d08be11b42378dc11c6a0fce9bb83270f7e0e941f8817080d755cc42987f110a220d441480a3036e171c07983f3040601e403d806b10f317fc3e1484b814608040db481799aa346c405c0a32d120804405416184f60582303c1ff0c0d202e0db88508ffb5a543da47dd864e53fa3edce0d1a4e38649718cde8f93141430986210dde006415a877928011d1e94689168e770f441e98333074e00b20b0c6b5041209ac0b04017802e184c310899f0b32087e35788ee802f13acb068f4f134a1afc3258016837f1af44bd41b7906a1fe408281010436087c25181bb036e06fa39bc6210695192638b84eb0eca1924325878f056a05c41fb8f110f261b6c21882af07951c9e2f081488ddf184c31082b08dd71b1470e46e78c422692372d2f92d11187615f861c876f516407a43b59c2e14b461143b1876e0ec41da92708d4f0b84af7469f8ef2554a34ac2c105c21d8c39c8851080a13ec16084dd05c21ce4b3b86290aa2213c03e808f25aa003c087468b85e6575233cc7f904b919ce1799355294a25443cb46658582317c3328d308acf16d42b34665a81656b22a9c23f0ef24fd2091d49b0aa61762090c12102460d6a321ce2b2b5a33b230ed4db2ab22782206c4fb0ec6103474a45fb89c210b2209c69f082517d613d82fa897b0b3c25e45d385c217da2d7c2090481163e26e96448acf198c1de93008aa70b5431185670efd151626e855086ff49bc947837f20e9118e2ab96c300761cda221c08b20ee060494d43f1873e16541cb43c3a5fe0972147c0bb0ebd0a36a8a84ac84a30f0c77b40cf80c200843cc828d0a8a01843b683dd042a033c065846909e216b445388ab116620e444887f10f9a1f4c9638d550dc224a423192bf0886580c220825101ee028402a817f0aa60dd41f880710d4e23943ed41c7839607d44c140618a8a135403080cf028a22cc3e9828d038e4b1c6ab41c78196051445987d311524b643fc88a710721c8c1ee82150042) (ReplayFast.packedGroup 6 0x12540ea8005206244ac95491e712824332049d3f5115a261203cc093276501de00d879903ea0464144801b008a1e6c27582f90a0a1e640fa81230b560b5431381ed11420f441e9942d074e0e940e882ad00f21b2c4cb8327083a0b24130800500ee2f2c924846f17a101e6328822d1f0901de31382d503a206ac15982a70f3607b427593ad024646cca768992808b006c0f6801b01e6046402280792b3a13a435a877305aa07140e580b101ea090411f82a504161d643ab842d2cc210bc25c8077236204540168065073903d60228799013a03d46358c830a8a32c207ac01b023203cc02287730f3201e4088809d01ea1e643d28d5f258e213c42892d10ff2050ca888e750409050e12e8df48223140c4cc40f59a0a346c2a28d3a816313a435a80ad0d9a090411f80e5054a1d64481811480f3006c08c844701e601143b987990a4a54940e384510d6a0b5403c9695095e133407a814303862374058816f0eb21d5c08888c707360d946d68d45014a108a088c01b05aa03cc08c80450d6a01e4b4a84af01ea050c22387730a4a11443cc9525038e070c46e84cd016205bc07d82210eae1d640a98111073e068c126831b208201bc6ca41a3a29a44e4077900682df03ccb4a84b3095e054c08c801b05aa1e141528115139a018c8fe91f3215e0f046e840b191ba14942289525038e054c04e80b1045e00740b791fd23e642bc1e084231aa1050e0a1937b1f4d050e9e2811481eb011407980792d2a133425784b10036046422387730f321494a9281c70d6a03ec16a87650022050cb09816f03a20ab41539265048204543ac87570e820274072857923c21cd422983cd069e108c6b584731a8901e600d8119088e03cc02287730f321494a9281c708a21e9435a82d50c46072c07a855304821d643ab81ff054a083449c81a3067e01e4463839b06ca368203cc01b039603cc07a85530232111c02287730f321494a9281c70e6a1ad416a824103fe11443d285f30eb21d5c1528623041a24e40d1833f066e02ec0b6883d10a6054c03c92c701e2354481d8fe7077640fa19bc1532a7a194c1d58079049b03b40789018834700440b781a301ca093419b804a849b194c38141a382a60454329850307560c5c963884f107205b406580ed0bba454207ac01b0396071431186150be6046422380f3008a1dcc29284510f3254940e387a50d6a03ec16a8765013a068cb2d80f5067e09321d5d21d2302032c2ee424d8eae1d6403c40f5808a03cc35a801b03961d9416a811901f6111c3b9852508a21e64a9281c70c2a07140d1965b0eae1d6404e85f30f4a011c03cc0f5073e35446bf8d6b00f235120d1cfab012a50ac05893b3002205bc8d981d70eaa068a0e3c24d170d068e203947300de36b2022c01b03f2011207ac2dd060a12d442886791bb9011608c87b50a0a53d4223801b01e603d414388d3008a13a4360959d0246072c0e3809d23662e1c5d483c30609011608c87b501ea234c22382870b561414a7a801b01f603cc292845105c6068c3bd8123008a070c4c240458aa601149bd41a38f6a04642d594f501f603cc00d83ab028623740e581c32c1a16c4259820b034612540ea831b1ba10eae08c87b50a0a53d400d80f305aa508411d823f01621c7c3be8123008b01148d9824d896a2f0207ac7b5023216ac2828447003603ec07982d50eca3d2c43a80db0352071412681d501ea1d943bd83ab084903d610480bb2c1a090411d84cd013a098c07a8f850fde1fcc3f886350ff21f3c42983051aa236046bf8b870ace040a292cc6b19363ee425a44519a0a3ee425a8d30888f07d400d4423896a154471c42bd802202ba102cecd1c8d03ce00d81ed1abe337c00d81f901e6111c7dc8799040a152c2b7852481e703cc0fc801a83ab11444ab40f3888e3ee42a5940f0b8e18b427482bd271e214c3f8884f01f60a0c00d87b511a607541fa83950756028c07d82f9003616c40ff8505057a0b543b286e50d221dfc4e585ab002602ec36480f283ab0af49c788530fe2213c7dc88d30a0a0be42d580bb01ca1b2405180f3803603cc76890db229207d40ea812306b6456c0bf84228c5b0af49c7884f050602cc05187b511a6452405980a31da20af47dc90db03aa0d6c1008664888f006c0fc84468b8f223c59344479abe111c170852505c2152c66f856f85c20af4362849d0d6d152e2b78c828a4b37c44478cf4840b37d467c82051961111e22387991c39111e2a584471b0a36046628d511616149441b8d748a4b13742378251aaf20942223c4470a9618b46fa8cd5164e0c1442987f10a4a171c6f3462d8c5a314c26e95de8c5b081466f454b9abe152c6e8456f911e314a2a5ccdf05be223a223cdf319ee32b4102c2dd111d01ae16e84b48037357c03584470036186c2a5959d05c208122a5c01b0f363872251c5e11349111e2238c2288a311bc9a3444b859622f2223cd5f088e0b84aff8dd0888f006c3cd844705ba112a223c79b088d112e0f98cb0888f57fc6fa41c18596070214cc2cb118501ae6118cdf00d6111c00d81f31a0a080400d8c6b03420b8c14c812f03f62e1a035c44700d6349a223c01b03e6357c22387a50035111e2258119088e0a24178801b0f362f546588c4319f204bc16e80a32bfe37d4a6e861b275a0f448a195390229112e08c82f10036)))) (q (q (ReplayFast.packedGroup 6 0x1d42173c7a505ce035c254813d11521fe496580a519465adc65040d7884a04f445488b325b21f4c27486bb0326139c178840f093e17cc9d6873b01ae0452207ccb9142e2f8a173c2e7095204f412488b30ff21f4c20792ca895311a42388c9885cf31843d282c105ce109622f846908ee32ac2528c7681574d44055809929090a36030828d192620dc3b3850301f61bfc09285450492108e3fc95572595103e05292c718b50a36146877519250a361608c61051a0b9e9b7813c851b093c965809d192610942388c8a849f1fe4124c85103734b1c62c413d8afa325a030c13d00c106de28282f90ece03ec0db413d819e0b74124813d0372189cace89ad09e212d470041b9827a092416082dd05ce12a42788c21096a0c040d08e010556213c428835b2b3a02744148606827b092416981b909d60b0428282f90ece0b7407d829705ce12a4180884f10a21fe441492cb013a04f412781a106b607fc15c840f2ad5093e25a8c1e827b13ac09e424984921c8c26b42498372093c067879b0582135416e801f0e460b7428384f11c2612d41248f0b1c021a442f982ab260e4d6404e87e8849f06e421186d10e1e1c24013824f106e1e6c1468d2d2a5e0a9c691428d849e0b0416e82a70b5607ec25a80bb051a2eca211c8eb03710b9e26a86ce83731c8c28387b503720b9c30d82e72b3a0b744a284b51c150b9e39185070f6101860308422852f228436081f5048e1e6417c883701270a1c04942478c4e16ac0a0c07907a1024e31388a101f6024a030c0cf00c21e64160814105ba0c0c42b887d0b5a38420a0c0610f3214143b380fb0af213ac16e82ab013a381c09ec6c12b3a0fd41e5932680c3018417384cd0a0e1edc2a5829503ea04f416e814126a60aac123885510ae02740528691104e21f42d682971c0105b67c6816c852f3c9c5da8d251266367c0a9818780de061a0a0d35310ae21f42d68e0e827b03ec3b38505024a1bfc2a284d305ba04f49a982ab0ab6215c05285f310fa09846ce8477028104f6092863501f61d9c28286ff0a8a0a5416e82ab048e4d4c04e80a50d22213c699813d105a20e45e1815303ba0a5c2d580bb02d9152e2a582c105ba0aac18188570b62029443e85ad1c6116c616e82ab013a1854247958e85cf018426682e700c20b7426a85b10b8e18dc31686228c6f13c461094c31c1d18b626a82dd1352117c252846908ee5aac6db462389aa0b741e2875108d2256ca618c2c8b8f0b74155809d0b8e1aec79386158c2a13c4709461585ba0b04181885710fa13549bc85ad08ee36ea2e3c2c1060621443fc96310ea213c448f8c3a8b631354282876705ba03ec37f81250a8a152c2b7857985ba20aa2b7ce052986307a130c125091216ac1e8832b04c20e9c98181b107a621ec328454b81f61d9c28286ff024a151416e84b51c1115169a5892f090626c44109444899b07e4030879f05cf0b74266852505ce38bc3a842e785ce26a2292c4f11c2113a6068935085cf135422f967f2c462784252885705ce3942266c2dd099a12d470344cd89aa141417c876705ba03ec273934b07ea0e9c71294c705561a4404e84310666224a006c5050ece03ec9a583a7112a02b40064423884613a426685070f6a261c06744e983f2133626684e905ba141c61589e10556278c42b809d10fa1ed42d686cd1c2913a606782dd0f4a186cace882b1c85133626684f305821b1470f80cf0d6a01ee27982c10d8a0b7461289e110760aac3a88853014a11dc07687f11c0a01ec2e844cd89e61e94067861b2b3a0b744b787508847108c28381f90f6506a60d493028967123c3a144238582108c06784cd096630ac3628c24899b13344f0884f25a21b5402f8e2088470b04067842309660b742748c4d18960f1461a86bb09aa0aac9bc809d1e4e59aa274c3ad0cb20b7461483c5183e139c60f8c2709aa0c0c22388510a9a3082211c423099b389c4f0885710fa16b416e82ab014a027470a84251c15108e4f0885710fa16b432c805f0afa384c7128477084512e636095490f6912ce2798c2a80bf27c402f44af89a6530c5f344518df656da223c2c309e20c0ca638f0b109e4b442ac94ef0f1a1b8c3c144258d7655f2211c7a51c5213cc22d8e09125e369a02fc2dd13c2213c42b82471e164b4443e805e87af139c2a6405f8ab2134c279965d1cda143c22d868108ee1a9402f88e284030804171880907ad101e388870b049e0a9a1e1c2df12950eaea308531261d0e6e14895d286fb05fc8764337866e357a1b8c48f06270c9c1899376869f0b7c9a9884f10a24b54087805702190d1e16f86f0866f337c00295eb1c350c4e1d283d12b1a1efa15ec5f326b10a9e1e89359066210fa126c14301e508160458385070640ca0eacf850e7a1eda0e3c1e7297d068e92991c502fa47f20b7d1c520aa0604929414382860df41bf414386ee0e0c1c290628247066c1444111a4a641540bf91fc81eb41d4b0c837120d103ceb40907281b7494c920838720a902c603280e0808b23c4045401d83b60d1a00dc01d05790016002801b008a189c0f684eb114207e43da87fd0ca6217cae283130e9a02cc03bd24d22be03c482b40058036011431380772b3a1e6c275811905f214143cc81f5024616ac07d88a1075a06d41e883d3074e01e404982870462528416480db0656) (ReplayFast.packedGroup 6 0x1b04ace8717043a1f247c280e503e20a1ca728344804f005c10a802b0a0e1254013812983da16ac28284eb05a60bd4b068f4f0d7e1abc11487dd056a03947c2937b0b4207a415681f1050e561a013c5ab002a07b4169850505ea1de43108613004e0664325949b00320394094419985a61de43108613004e16ac00a81ed0a0a0bd407d81490bae3eac094888301c904a605d946706ca36ac6dc844b1819009e2d580150a0a0bd4013949b0739009e2d580150a0a0bd407d814902520834013401580ca0052094c1f1293e3f3a013d37b048208f409481990739005e10a802b0a0e009c00b87b483670fd49974193a83236d20b6ca91258d0596233810482c7382c2c08c2a829711dc2dd8da482832cf431e8b36827f2784564413da3c2075a068cd670c7a07ba049d54510d5017e59b83df162900ae00693f2803f253c56e400d801a007c632400d801a007c661401592464dcc7c2400d8056007c006401397062e142308b8c801b033c283800d03f2004c3db88a10d820be42828013001a07e428380cf002a1edc45086bf03ea527c07d9339092a091c02f892710ea14fc2d594a120622e0202fc50705f21edc04980ce802b0a5c3db4013801a07e40678799052a07d400986bb002a017a048c15302d9017e6808d651aba2e0406584690b5a18cc455809d0fe23c9c07b806f1a810056282876701f6049437f854480271e64009813d11521fe46b28e791ab5004e006879903f2033c6b08d651ab60a8473c83df1002350448694af04c10036067850505f203ec283813f001a082441b8023002a1d1c02f87b705a61b04ace871723861bbc30981490b563e140d9859d017604f40099355115609e43f8814b076d017e2828747106e082417c876701f6050416984eb00be03442d54015819e058c3cd8140801b04fc067850505f21d9c07d8507001a005427387b705a606dc09e88a7107222440118d011ac635742788090802b04fc99c8d5b17f60b2cabc96b8801b234c09f80cf0f36141c0a0800d027a22a400a8d64827b16b46ae401589ce1fe496c94cf13f604f4aae400d89ce141417c876701f64d2c00683a7074a08d444a8015002202b4199873b2d7e1864358856d0b32526c32385a4828305046b2416191fa116a0a0cd5b2a5e358a09fc0cf0a0a1e640a0879f0eea09c42e4827b0d1601846ae816502c24fc435d813e82831e643cf81411aca3574269814511524b646b0889d17f5058627884d5028a22a43fc92d9136a05846b88581180d05861e2833d17f905063cc879f11a6033c09283ab04c205842d580fb0dfe141409287670a8a050407d86ff0a0a04943b385452c7609fc49541618f3e07f20aec6e1095a20fc39840d789da19da048c2e30dc2032ca31844103fe0fb47ec406184f61c04339405f898e5542015c01f005613540678d6705d6017c3d28d610c7a1a14a5e83df08e211a46a08d5b125e357202fcd6709e6033c26a850704924ce428688a711524b443fc8d6300be356c4b8947d03f2160441b8c208057008400f8d6709e6018404884f30d76359406b8d5d00b600ac680819317f5035e27384d50a9a24bc454815d1a8100ae234802a812335941e28d5a80c3007c6b3806103f213546b18d650dea2fec496802b1a0220dc6ae40619ace135402fc2eb1ac627146b0402b85d61d8c0d082cb09aa399ca5e964d04a6229c45488b30c7e1bb4304835b0ff210142e680910209007e0308c5100c20f74030802b0582135416e801f063e337200fc0610056007c16082dd19c212d44f58cdb07be0aac4d18cca803f017c01582dd00c20f7416084d50a0a1d9c07d84b5003e0c0466d84f110a2139c3cd8cdd0ff24b64672934b2596251c1d3809d0d224c9c03dc3331129017e0158061128a339a015c06107ba0184015805f0f32338a02fc06100be33949a9885710fa16b466e405f80c200ac16e805f0556029466d405f8a0a1d9c03080fb07ea4d2c1d28ce30f3e1bfc09284830ca2166c229402b804201840b0805f19c600ac67386b311421e9403d405f81ae100c1d684d505ba33946738cdd0a12017c223416180c2093c671802b0a061d9407d934b074a13ac0b0897c849f018412780d799ca266c06b8cda849f139c26a8ce519c6339c2dd854d09e6332c454815d88ee143206bc4f30789018603080d702ba033a124c2d3097105760ae84792caa093a068c0d1291506e60528ca082c7101c7c286470cda0a9c358940082bb057441b8163036e322c308824882c720dc64a81630d464b64124416382ba3254645883705f21d9c28180fb09ce4d2c1d382490ff24b64965809d128e1a44993833311c105764a28c9681af033c030828d01ae058c64981b90952057412741b98a0a1aec0dc82710b921c0413d868b0b3a19cc328813f827e17bc98182c883731e6421281b9049f399c646416381ae141c3cd879f1952149465a846911b622a41e287f925b2327c9658947093e139c09ec09d0d2217cc1e993070fd1035e1738c9301ae12a409e815d884622a206bc5070d76093c06b845f027a22a43fc92cb013a0c3c3d940d78d76093c0c9827b041203ec06b876505a6567438b830f0a163d2c11d861302c609ac445815d0eb9035e35d80d7049f093c965809d1e4e06e409e85ad08ee31da0dcc8b30fa606e2173c2e7196e32a427982e108d2)) (q (ReplayFast.packedGroup 6 0x356a128c54104a2358a1abc95910a106fe28280fb0ece0fd49a581bf074a0e9c2cc807b1f0a5114b51859b02e109469f9847909aa094212fc2df04bd093e0098cdc8297134c3e8824f1c22052c2864345a252439421e9118866b4a3c045818120e508e645487f90472330a191c32d073d0c7e1f78412862b4ddc193848f074a0c84b5143118c4e0f4200ac0df00290c3e0f9800c861b141434587b6847b08f46b042f595c62b9c4b58ad885c7260463982e31a1907fe37681fe80b700d402d42e7858e4c520eec2dd03b90b26b108146856b13648db414388be050a150c00112610a563cf829484930b7c124429f842a00aa14bc2ad1399019e0bc806681530b1c054414182822b6a054c4cf0152006627a80190a190a3609791e884e3182c21542618a36422a12fc2dd15cd094e3018dfe849f338c7738e0684930bb41748c72848f02ec314423d87be350211cd5ad1ab508d64fe8d4a843b53f4082420b85b632ea0ffc5431ce9071e18684a6836f2c045ac8e75169506b64ef8c1c8333075c3ae416d8ae60c0a0b5c4f5135d059607f81ac82c7280c6ac415982d2263a094c58525b227ec34092d90ec20b3caae89fb080a0d6c2ac85e5062904561d281d681cb06ec0c1401380264fca056c4d3059e059202dc05302f63e440ac40178a6214cc3734013842a00ac0f68013042a00560f9802a8027033c10a802b002e004c35d82f501f6141c00a805b0ece1e64a5b875903c650ac217966127ae4d6202dc017002a1d5c411821500560bd400980170d76045400a827b015a1efc05580e503e2100c39182d32b3a1c5c309874111d258940a4812903e25654016816b2062016c0db808b20e64a5486392970ac200c42e0412988ee11a46cf40ad8eb2005a00ac2150056005c00981f1022a1aec17a80ad01ca00543cc85ab038e04a40b196251f0a4d5c325866b054d058e35d86fd0dee1e3c15381e911d24992094c7990d76117c3aa81291d56107c11f412987a25afc474809d236618343b7850d2b960066ad588a8802b08540158013002e1aec05681f1022a0bd42838015025200640b687bf2622553425187b282531ecc0b1959c802b085401582f50026005c35d8115015a03940f8848f002a0064a1e816d047e553420f83d0815b04a419980ad2d7d005628387b3042a00ac17a8013002e1aec08a80e5091e07c4273850705a6567438b86130d3e592c00a88e9055a083420f814903fe0664998859b03d107fe8d9816b0de5066602d81b712a903962738333015a0394acc843080b7016c5cb416789e624f2094c20909d2059c3794115890606cc0134013819e085401581f30025044e1b7928080b72ddc02d8ba081e712c442640418e9e08fa013c2f52b2a238200cc2ad053e58e48e640158f661ad43fe94e5047d004e00b82150056141c00980150a0a17240f3868a802b09ec10481ed0f660b4c27587fd03e21a7a009c215005607b400b850700321e6400a80130cd60752009c2150056565400c85ab03e2071c00a80bb002e1e643b381ed05ea03ec28380270eb252dc0f194d927ae50ac1cf804b11c2004a013c0170f3213542d5821500560bd401380e529ca4dec11f853f0d724c3c0f44027ab2a17cc3cc82f506ae238402094d9009646cc04e95cb020a2004486955d1779005610a802b003216ac05d80170f3207b40f883d1038e565475580790082039400a80f3004e1d5c49040f39d564b7c11f8013ad061cd43b780132b961d44b5c82db16f1010617a94cb06ae238419a82b4804f0e741cc87590e964fea00cc215005607b400b82f50a0e1ecc16984eb0ffa18840f8802700321d5c2ed816d055a1a7a00cc2150056141c3d984eb0ffa03cc01382f5002e07b40f88113003204a4020811509760f3ca64801106b258641ef8e2306223582020c0e526f620cca64804082c71ad4169869f0eba0ab4106953b0e4216840f44027842a00ac0f885070f6613ac3fe861305a607b400b80270eae075c106869e804f141c10a802b05ea005c0f687b309d61ff40f880f302261ad4169839d073e4cac12f8eab03d20ab49328241013a009c39a8b81060a4f04428411389d61ad416987650eb21d54249869f041a082c2008113022a12ec1e78eab0471044e07d81132ac60f2c1cc40f3842a00ac0f885070f6613ac3fe86210c261d940f6801705ea03ec28194cb2a7a05240b187590eae565c00c8129033211341e580f300de2e04182885710fa14440dbc3df1771066619196192c860fb41ef83191ac21ca470241638a0e1ecc27587fd0c26188400b94cb02921be410a802b05ea54f428181f10d6a0b4c0f680fb0d3e0ab40b6875d0892058a0b6c5cb2622165c0f441638176141c3d9876508be12243aa8445079604a44aa804107be0274694816d1ac104a66a0830510a2215c3fc887d1cca13cc0b140418e0a25541ef80a51c09009e234831712c613542a8401988e211dc6ce4017842a00ac0f980cf0a0e005c21a8215005607c43db87b5008213ac16982f50b56071c00c86c12b3a1c5c395821d0f9207a414382ad2b4500662d581c70a0a0b4c17a80fb004e512c15c83790252078c310869f00320a1a013c4eb055a083433b81e9074a192c39b82b4802f085401581f309ae033c00b80271aba38544a28e10804f005c169821500560bd42d581ed004e) (q (ReplayFast.packedGroup 6 0xd3a09cc373006a05ec04285611e020ecc3eb87d5268222d409c882f040240ba207c58700aa4efa0acc2ef0e2a0562203c4f9018a2172006c00d15c10fce00683f2876b00341da4337801a0cda002c00d00090f8600683e0832300340c84405801a5702201c00d15fd10060068fb887ff00349ec43ef801a32ba1f1c00d07c50fb60068e5687d700346e843e7801a0faa1efc00d14c90f76006847c879f003471543c7801a34121e2c00d1a610ede0068c9a8757003471b43a3801a38e21c5c00d1c190dfe0068d7486f300345854365801a360a1acc00d1aa10d5e0068d7e86930034620433d801a300218bc00d185d0c3e0068bca85cb00345af42cb801a2e1a15bc00d17a50aae0068bd4853f00345e0428f801a2ea2145c00d17310a1600683e684ab003470d4251801a385a127c00d1c0509360068bb6847b00346474239801a31aa10ec00d1669082e0068cde83b300346c241bf801a37d20ccc00d196105c60068c4282d700346d0416785da13ec4318913100a1e2c08681618da20a3a0a5d457079d04963898124828b45ac89e80ef201d050e34e842c827f1da43b5814882530b0498d4101960e26ac25a8b3081f7003444383ea81bf003461140d3801a349a067c94b1c0902b674d87cb108902a60cd85de814f029c75c9256814f1a444578eb924b1017e02f80a7210e0e0c83c40a787120e1494e405fa1024ab41c39294804f09340a1802706fe0dec93a4027870e5922011c00d1abd008637d864c8033180c3008bf88027276c632400d802602a401184f3001a0b3c01084d5019e00640b08027198e33a414284e719f6104467788370a9a32fc42892c6804f008c006838b0032330a006c01919ca008c2798019001a07b401382cb02c2017c6618cdb05c22514671891b0555017e00c805f08d2337202fc02309e600340f6802709aa006428688b30fa6285c661402780322f9a011c019037d008600c8aef0032034c6614019801a07cc01084d5019e006422f800d014e11a423b83ff01461fe49b188a90d22008c27384a501be0fd42168429008e009c0b5850f00be03ec0568da281f7029c6d440df814e36f42618d4280470084ae480230986356a011c0a71c15008601083ff0ff2214401195b91ac9008e0538e288043008c080800d019e07b406f802309e6006426a82c7004207cc2348a010d6603ec3669583013a08f410e40fb89aa033c68184771a862ffc46486a11709008699c8021014e200a06fc02309aa152400680cf09aa008c279801902521bd40f986b301be0ffc23b87f91152143c07d9583047904a62838129062d008e00c80cf09aa11a423884772bbe029c4db8d731a921ab46be40198046006405384d507fe1fe442888a90a1a34bc4b080a7078d006600c802389e6008a007d2d50ec60bb4ab2959f0242003a094c8370231041e0b8940080330b1c26a80a707fe028c3fc80191152143408388371679041e0538166804713543e04021814e008423c8477004609546a340fb8192350a054c1f3001900ae36983a2802b123c0cc400d805600340548101002a3192054c129002b03ec054802b001a0054080c3572b71005608088cf014e008400a84f31cca11e423b8d5d1ac635043d285bb1ac9040627988cf08b60bac26a86b71ab503ee054802b001a0bac26a83ff0d6e1fdc4ed88b0815300ac006813f06ae0d22015c0a7015203ec01583ff0ff221440838ad681f702a414f8aef01520a7c10582cf01f6051406781d9002a040426984f32b5e1fe440088a9121a14340a584b31321082e0a284f301520a7c1058af715d625141608af50d8a1e94579420b8152029c5838357020d07660a282eb0152029c0a0885b10e503ee0a284f301520a7c26a81d915e211c422d865b15e607e407d41d985d613cc1ff86b70ff222a422d8b08828b02a40538b3c815302a40698c648253029c64b40a989ea0a7c06782e9028a134c05482cf0516082c11c8cdd0b76332c23b8019297a1434172964d29ee027c45388a903b204a211cc1450416134c06982cf019e028c00c845f08ee12946a040a9828a0a7c06780a70152339c16784d3014e0ffc05188010032243422f84770e8636a20dfc0a719cd051614f8145037e034c6b280d309ea1e946618e811ac5082e14f80d309ea356c11c845a837f0a7c0698cc301a60ffc3fb92d129d635820a2c0a701a6359a054c0a71c16339c23880a8827f029c6b3410189a613cc15b40fb91661f4c09f8b06814f004c08080a7061e04040f980a701f5049606e84568203004c0538ce1037e09440538125028a082c080414584a206fc05384d5024a0d941ac8837049e051445492d9067a2f9a1b2c0a719c90d660698aee824b07b409241bf814e3384067879904a2029c069835915de0f7c6718ccb09aa253c49b8cdb09e2337424081be86b31e6405389f884a3029c6614125814e0a7c00680fb81f62bba080c4af19c903ee06980a7053e330a053c2510f3e1354aef80cf042a0ffc07d82510f3235940538d5b09ce2004486955d0be63d3c05193630d22037c1bc8d5d020225f207dc0df019e0944092836506b203ec6ae4365824a0d941bcc3ff0ff222a406f84d5019e27b46ae850f0b7608f21b2c359024b09443cc8d6481f7141407d87670dfe04949a58483074a51142cd93f086b7284412f4359814e) (ReplayFast.packedGroup 6 0x41b2089c03502f6060409d93af24164f5440640d9811659a406c40dba062009c102833300be03641c4921281b357a481f405fa0620324102811d004e0eb40da838507063fc4800904300e600ec02c80810fc21f9c45a87b9102a023409d89790a4215742b0806502be02e402f902103b60e44a4e800922e1032607a80d707060dac836409183f207d400680fd0bbe06a427183ad03da02449d683d107a6265c19884c1074a03243ce872b084e147c329828900ee2ee42e892430cba036a064c1b51726032414387af0bbe147c1398125106603d402280d701b20db41c1906a81b3113480089412105035e1c383850225032620185df0f5e147c06480d711761e5a06bc599292503261b380f509020e1c91a409183f207d400680fd0bbe0eb40da85f3039a2e4c06b82af270e02dc0649529083a107c12082890121035e0fc862703ea003407e815b03da045c5c986170c4a177c06b812b050e1ebc27f80d90792106c1e58419047e084a095c20905121a243d782b10a3e029c24f8b8b17b60f949bf40d783f2189c0fa800d01fa056c0e681c50be6045c0f682b905b2035c1798b8117720c14427831d25a22af422d8b6881af07340fc81f5001a03f40ad81c5057207b408b8b930bbe035c17d81f709fe0ccc1e483cb26960fe4034c0e300d225e207ec48b064e112c3df40d7801a07e40fa8b930bbe035c1e480d98a3e009a06bc00d03da045c0e681c503f2189c0ad82b905f613fc16c81f50bbe0a1c30b862509c64c94b3e81750936132c20b80a7093e2e2c9bf8bda8193185c31283ad03f207d40da82af055203f4264938726ee0964199897901920a1c04840c980ca09dc4c4949281233af47508f5b024e3c1a030c77110a9003600281f90852003431a87b7023200142d581d51f0a1cfc1af839d0255003600281f90f6e018404884292a820cdc00281f903da249c186868b038a4eb4006409180c210a400281f903ea07b406980c907e652dc46991fe80c300140fc87b708520cdc0fa81ed0f26018406b80d9012203261bc802304aa08f4069821d060a1d8416183f30186213c4168f8d2bf9024619b80610b5602ec011812b01221aec06440d983da07e41f5800501b2008c12a89ab1275036614a835702aa190418e40d783ea0cdc00281f90f6e07b4214879300c21e54a6095410442035c2c8859b01b2207c1ce80f502d5036682788470499035e21481ed03f200342d5800525ba1fb419b87672a820b4432892eb0bda1c7c7bc8297209e455c03280d901e248c406b923d0eaa123c240816a84430eb40fa8337000a07e43db81ed08521e4c030879529821e3c3b382d1036a0884a30865125d6178c0d58f7903a247dc827910d2172491c9208227023e01cc018858d248a02042ac86810fce14ba07ac0f505f25862110c59b0b2207d419b800503f21edc0f684290f2601843ca94c10f1e0cd411082a123ee48fc918904f248e089c0bf837511721d74165828b091e024219ac59b0b2207d419b800503f21edc0f684290f2601843ca94c1036a022c19a89bf247e48c44bb904e866b166c2c881f5066e00140fc87b703da10a43c98061103e0e7408c824d066a109407a82f987120dcc93f412b82560942110c33704420be408c44c386de0f8a214c1f9085100360118441001a0b0c17e885125b209444b583ea8977117c24884870ba2177403780c51faa36d225cc94f1b9a25ac70444b19ac212be0d382c105fa21443fc951d1c0912b696e87a1279d12a60be9036894f12243d7427385e60ac44c7827289470b442d7449f81462dc224ac847209d124e330819089130a1c49382888907060491a448186de4df221bc4370bb9100e14d93c483ef100c4aa81f70a3111f65958d550f76378223cc4fb261111de5c18b8b2a5e35921ddd22d24820eec85e4471872621a20dcc30510a21fe42c7825d10aa1f3c5e381b91c7a2d0c2b385371c821e84722446985be2aaa133c2670541119e2038d7888c31c7448092d1160e3194a758d6688b753ac714444d9fe20dbc861440392aa100c1bd836320d9100e831836f24d50de6201823905d20de2225c3f126b60e7a083c1070291112615988d6888f532419c92df0db511165928b2b1ce22cba132c26529bd10ae431885087db137c16081ed034e0c0418e88510be612f4260935885b7029445f42b5a9061a5c483888d05690a5600283ec84170b84a784187909e0fd423f8e94825704ac220842501a6008c16d92c70de2215406f882703ea07b412683f30b6e061a095c441085604ac10595eb004504ae14a812a8883001412a44318c0616f2095c4df004604ac06f442b8cb210a600287b2884b045c0b54423978a11cc5ce410f8c02043a0e3cc25038e108c3d38c3b0582109408b8ad0884b108c3d384f70d8a2f8c170948717ea082413d82ef226a2162211c0050691071e211842515920b0c170830304f6082442781c710a1109616188df29de1bb45f74423822e037a209c5312b0110468ae80eb20a9094e80d918901e244ea0d6c1ad082218141294411940e37e21d9c943158e180c596435994362ca20e0c39d290a50da0cfc19f03810d3e1ac84ef06790a7e11893ca81231004182884f105a20e425a83c5053e02441db410f859e1c742de93c3120200e496a8121021a27d408741538472054c1e3420189f6))))) (q (q (q (ReplayFast.packedGroup 6 0x46d485a921f2442486c02f865d008635840d380ce825705fc03cd0d323de05ec02f401d83ea0244036800d03da07d40fc811701220114017813b06c201e406c903f1fda03349e79069003a41da03cc1ed03ea07e4006811701220114017808d026a04ec1b083ad036a05dc0958e871fe2410c74291b300e600ec02c8289050e020412280790fc2421445a858902bd05de0f681f503f2003408b8091008a00bc09d8361075a03349e7817707fe41bc0bfc1db1916253c6324177a07a411c8538155a74a0f8a09dc625049903360fc81f5019904d60f681f503f2003408b8091008a00bc1b083ad011640cc09d80cd8b2a09642ec862507a102361b084e3075a06d42d38003007e46cc76280d905120a1c10a81cf204e0b1409d8905206e4b7403cc2090ca64a342cd82f3079900fe1d6803f0116409c7f2813b00e6244481b8061a5ba4a341c8859b087e0f4a01fc557127e3fb401e9385026a00fc10a80b31fc500f6408803390ee0f8a001c361075a06d4027803d0006155c066400386c20eb40da808b092e017c851909f06520cac2c1800301b64292001c1b5075a017c74e84e300c2000c0198911213242b404b84a1251a166c4bf814880c30efca4c87d9215a21dc1c883e70cc242aa02fc04f00e600c43e394b8807b169c06c818102fe05dc84f402f875a06d42ef80610a3e055402f8b93236640c4144821502ea06ac017818102fe427c039803101021f94430938301e203bc8d6914100f245d2017c1cf1fca01cc0468081005e00f401c902b200a519cad29440839f05f47f3807300764e049cb41ab83563fc48198073007604720d5c043215205de0398031023b0204046c7e311020f8a021c04f023a05ec01a90b500e602043f087e70f722054046804301e248149d9914e82eb05d4800910502f643e20bac1751fea05f47f9417583020df202fc1550bbe017c0358fff070e44aa035c3850706400202fc1550bbe0eb40da806b236640c41448287070a0e0c1028215048a3fc4821805f00e600ec02c801101024cdc41087e10af6421445a815f83b6057a035cb67170201ac5d941558bbe0eb40da808b01b22e4c013812702aa155c49f8fed0712431a0aac3ad036a432449f854f0aba1584a339299253a00443139609266d049e7fe91250712448a089d103224a43948948557039d01b65c0894f176501861d681b50a3e177c09380611726044c06b80f480c3036481880c900c20554036803502f6441485a84c300e65514440406d80da43e20aac18102fe01b48764061827604ac0be8060824f177c0aa80d920620324093826d0275049e093920b02f64752093c18102fe46ba022c00d09c60eb408b81f903ea07b40da946b0482049c02284ff2c2e147c0b985df02aa46f4241904c82ab177c0aa417384ae0e72022d46b04b6138c120851f0bbe51ac1d681b5008a05560ea821301ae2e4a022c5df28d6054413b804502aa035c0c085d12511049e0f681f9001a138c1208091022e07d409382730a3e05cc27f85df28d605441d681752c2e44440bb8045030206aa0bbc08b030248fa0bac29501ea01820b9c1ed03ea07e40068091022e049c139851f0bbe51ac0a884e30a2e1ebc16a83110c4e111c1e98011098250140b981770af6062c13b8175052b0184145c0c906da41ea13bc653088603d42e841758bbe51ac1d6804506de036c0ba4273a8d6096e12b82218a3e0e72093d46b024e088412bd4d11032093619493e484430e74242822084833b2c2ce86510bda0f4a110cbbb17022acc5d982db176907369fc90c9224a01c403987c6824f51ac2ef8b9302260dbc28f80f482272ecc36b8b8081230eb4006811703f207d40f681b501fa177c048946b02262e4c0fb81cd0426049c10ecffd06da4002093c12720ea3fc4819836b127e41ec2b0841d210d049e1b6808b024e3fb2109d06d1fd63fec093902c839b07dc0e681d501ae0e1c226841d23aa447449f856125150756045927f2232049c86041cd839a0dbc1ba9124839b07341b78b92839b022c4bb90c9127e158c2b08b9324de4a7420e80f4822751ac2ef83ad036a044c04581cd006a0604864923f24fe4494039852308ba020494f91990fc24e241a641cd82a2177c83a80610b7216dc70f4113a8d605442ef804502264444291845d087205d48008ffb06da01820bac181226643a488e843d06de367a089c11328d605442ef83ad036a05d401a81810356430c7cb92351f2a4a240398289050e095c12d808105a20ae43f381c5119a1b7c94341ab8bbe0dbc06d8da51b46161c2c587bd0a464af20bac15500c20dac1b6851f20f50556836906f0cbe34440304113a51a3b2c2ce82a680c336946a08da3060a16d40304045a8d6177c022902d1fe640cc1b681910b6a3692022c5df075a06d428f946b008a044c0aa806d21ee03bc870406d8986036c58a8da318ea22042d4806d01061f8c04090a882ab51ac8e980ef22f1044ea35845d269e44442bd91bd01b7013c9fb84c2812307e40fa800d01fa177c0d484e3075a07b40da809123663b141448287042a1cac122851f0a2e1ebc06d84890e8e07140d582a707a6265c05c857b0a621304092827310660364089813b02aa46bc8768493236905560bf83ff23a904ee81383ff2059044e2ae8113025605f43308ff5032240f2095d04307fe) (ReplayFast.packedGroup 6 0x2c546a08c750a6e36a2001c723075a06d43d084910ca60e741cf946b064e00bc8188035007e00dc0018032807f12bc4ee403581b2194c1d681b5006a00dc0a089dd04920c141f1884f110a4b5444d8db5096a0f7201bd08500f2488201ac0030cbe00ce2549046805f194c27183ad036a2ee4022802f000600fa017d08500be434a012c007001a00743d381f903ea07b40da802f06c20092017c03d075a045c295802f006e1e8401980350086014e5c08bb900972acc5b38bbd177e2534100404596ce18f45df40438f42010c0a0824900de011201ac5db2a9a00d2022c0450eae2702022c4bb008a0dac2368473207a17740ed8325191501163ab90508087010c045903706de475a021c04320de41dc1b5907f0eb6415a021c17b241a0dbc90b403380662e4a01ec4ad0ca500ce3d085d1006500de2cb8eaf0bb600d62b483d0806700cc01a817b241a485c0219224806b01148374033a06e014c8eb4025801a00741d681f903ea07b40da87a10922172c32983150d8e075c3ab803d0166009418c8397009651ac39e8749042225e40328033006e23fc33880ed04a500ce8049143006a4522012c01d0e92009400e85cb062a00340f681f90f42194c36381d703ea04ec3ab803d016604fc0da851700660ab4157820f0d1a4b0402a829d0796074202ad14b201600d48a24033803a07b400687a10922172c0fc86530d8e07d40eb87570e7a0c5401e80b3000e0eb4347897509824c9412c9155006640548088437202d00ce8ab803322bd00f6168820d0d5608ea012c1f9001a007424881ed0f42194c36381d7075a06d401287490079014e04583ff006646e2022d04707fe41da01ec1f503f2003400e849103da1e8432986c703ae1d5c33f85cb000e1c8c1d68117036a145c39e8211007a091432684c1264a0964022934f00a648ec02a92c300664a9a02ac58b07d2036c8ce4053a0e240941f4908c808b0114838907907fe4122022c045006a022c1ff91d8808b4864913920f0087162c06d403d8ca61b1c0eb81b5258200f412c832b2bc201a201ed207239e00d483340258cfe1c8c3ab8025006f40a407891c08067161c06d40258ac21c1c10c8811102621dc47286a508160f8c91e4007801a007439181f903ea07b40da8007004a51ac12c8595005e0f449928315131a0d84260867f0eae1cf43a491e101663fdc01b803d006643c401a90fe807b435c01a90d8806f43f401a910880671f1410c90ee804b07b40fa81f9001a007400381b5004a1e8439e83d128be00dc2488eaf00663ff47fd90031ff20d8c2e84033875a00ca01bc3d128be0eb41cb8eaf006e00ce0198042806f3ff48018ff91ffe0ddc2e8402583da07d40fc800d003a001c39183ad0ad21e8432986c7004a3ff47fd9003006e17441ff84910b96075c7fa867f25824d749a7824504d60134a34803c806f0dac2388ffe804b07b40fc81f5001a007400385690f42194c36383ad036a00dc01284910b96075c33f873d0ca61c8c02192c126ba4d3c122804d28d200f4890911f2236438c21d85dc807b194c01e913707d243aa01ec5870bba00f41a24043808600d4046808a8087440c88591010b16015401ed3f707c500d601a817b010a014c3eb87d517024d0445a9385026614842b082c701460984a5140258ca62e4c2ed85d10b2e009201bc03722320e14238911a806f0dbc1b98471224500ce1b083ad07a23abc019836f06d24452019d0f32202446401b9112805f096451c83d0800f0eb40da802f01163ff484a9125006a06042ab857f270a001c40a827500e20d840938375090e0754419949328d6044a017c4e3075a06d4017946b048200cc01e90012006197c6d18491073900f6021803d012644c201ec055007a060487d865f07c100f64e7803c80874474879909303020182019c033070e0dbc88e4033843a3fea017c02f00d600cc28f8ffe80670e1c28f912a805f05d41d681b5007a00bc7fa910500c24242017c1750e4606d4019802e807b1c8c87c80fb0cbe43ec3d0865280670eb40da803511fe02143eb9341114a010c88b8327172500be7f98fe108c6400200ec3ad001a045c0fc81f503da06d40488045005e0d8400e80331ffa3fd47f98fe1007601b40ba9001007a2292036cffd075a03341ff8ffa806700740f681f503f2003408b8091008a00bc1b081b50066022c9fc910302f602143eb93410266229410a80a3224a048c05991568067007400681ed03ea07e408b8091008a00bc09d8361075a06d401980cd279e01b4046817b2202441c049c155081d023687683ff21e500ce0ba8043006642448478085006a203a019c06121da014ca5c80330fb101860188557114a15fc40a80072865010e882909721f2021401887d7268204cc05182150166437a00ec00d03da07d40fc811701220114017813b06c20eb40da808d003a010c03082210bb24f3c2bd80db019e00d4049805f2162526486240cfa3ae05fc8d74093806a05ec858807302390186027808b27f201842ec93cf019e05ec90490b3242e01cc04990a6819f01c43eb9341270a04cc2b0821502461b2c9224043803a013c0f681f503f2003408b8091008a00bc0468361075a06d4066804300c303640e6404389c601841b083ad036a010c0e28627025606d485a8f3b00be129c8d9404386c20eb49f2838d0256)) (q (ReplayFast.packedGroup 6 0x866318ad90a260b0418284b52636213c4288c7f19020fd44318e95190e1e746444007801a147428f81cb025a000408b81f903ea07b4010800700661e743d080352c160bd201ac2c105be24ec1818b69196a214442a88530b6a253c98d87f9104e1f346508cab04ba06241fa809d01e2050a019c3d9127600bc5738695197100be1ec82c10a8e223c181807d109e21443fc951d04ba027c017800f18aa5674651402f95aa567456e40078042003428f81c90396045c0fc81f503da2b5c5b1800718e609240128d650f4e0e04637829f0aea4a942da803b279e00fa012c4fb0ec6043a003c00d03ea147c0e181cb0f3a3594300805d000d0086006851f0392070c0e5811703f207d40f6802f004a3594300805d08c2001e010924b000e4152012c12d0f4e0e043ce829f254a00cc01a8b8f09ba53ac31e891325a61fe405d84110e3203b401283bd020500d601a85b51ac500d601a8d668077494c91f83bd217500d6a75863d122a4b4c412871901de0622019cb130c7a194c03b402f85ba00bc3d383810f3a4a940198035096a223c55a959d155900d618282dd096a223c2a38035168a567457c403590aa1f3c31e8567167100ce3ce82dd060a14dc42792d51b6a12d44478e0b2b3a50b43a98cf2805f00bc01982dd127604b45de82dd060a2154413893b1c4a16d40c2818910aa1f3c42887f9109e4b5416e854704ba159c0ed80eb021500ce16e893b167500be16e893b0f4200bc5ac82c109ba12d444785510c7a1b140dc8af7013a13dc35d92db169500be29b8e28803b0b7429b84b51c8900263628b58800f03c42de40039b6a3842000c01d00120034271800303960f4c1d284c907a215dc0fa942d038606a408b81f903da147c00082d9006a001c01980370f421e443ca80a70076490c017925b0cc2495201dcdc5064e12c201bc7af05f609ac01d4033804217d43d740218f421222003c1ed03ea07e400681170006072c1e884e307a60e9400e851f035250b400082d9006a070c0248237000e1e5403b8021096200be921802f0cbe494a010c1f50006072c1e8942d046e0124006851f0352138c1e9801d000207b40fc811703860e9416c8021006a001c3ca80770f421324493800901fa2e4c0199429022200bc1f68dc68067038c57d8252800f50b411b80490aee194c3d780070d5600cc0a44035a85a072c450959d0f3a269402482370caa194c019d59700650086006851f03ea000c0e583d1285a07e40f6802111421e740248237008500860d4800303960f4400684e307a607d4a16801d0a3e000408b8021160d00061d284c9098215dc0e481c30002099c7d582b9044a05241139661006a0702010c00d0a3e359400e800909c6000c0e583d3098207d41e8942d275a06a415282d9006e008401e8231123a026cb3081c1269a00d61a986548043003428f84e30006072c1e983a509820f442bb81f5285a045c0fc81ed029200848f09625006a1aac32a946b02e500863c8822d0f5e008417d403d807a0274952804508aa167c22b4045808a0c9c34c875d014e119c6b740459a8613e4062969a807b026c129934d018a00f41ce84551a8500f61a983551a8500de006851f003a0024271800303960f4c1d284c909820f442bb81f5285a07240e18001022e07e40f68265006e012411b8035007a010e329803f93ba01da01ec92701c6565c6a04037806e0a9434781490076249c3d080e3050e565c0538d4680771ebc17d827b0eb900de3c88268806b000c0e583d10aee003427183d3074a05240f681f90ca2147c00e81f5285a045c02482370d561ac403b8477022212c4017c65d24850076004800d09c6000c0e583d3074a132426083d10aee07d4a16811703f207b401e8259003a17642ef85930726511401788a10f3a0124113823705420b64019c077028227740c985dc805f0034271800303960f440fc81f503da045c1e984c1074a002400e85df072609642bb85d90b26511407e803d099250b40e187af124e122425880e3004a00bc08080c3018a3492017d18b0cba4632012d187209e03bc91e401d8aee50b400e85db016a368a00ec1d7041a1aac47c40098006072c1e881f5285a003408b81f903da06d41b094370e56002400e85df0f42014a00ed42d06c250dc39584e303960f4c1d284c90386001c28f801d0f5e2eec244847b249100765dc85b3177500260fa800303960f44a168361286e1cac00684e307a60e949d681c3022e07e40f6800906c250dc26081170bbe15ac12c87a10a56053424684532cc20274037801d028227742ee846d0fd5007683f907706d641ba004c3610992001c3d7848900de413c82983830a3e4142003d437099215dca16814d091a59843d0822f044a1d7413582fa800700341d6811703f207d40f681b5003a1e9c0038025000600bc3d08bb90ca600d4004803303220e1c837903728d605f408d4009828227745238c911c42388c14282c10106137c27d855110fe18a40508008806b194c06c844328d6050407a8249097500be3d0802f0b6e00d40379074806b16dc3298361075a00cc0a0865d049203a40ad806f1fe240cc8419053097601cc01d84b70a2e009c04090870792170c3f39013102a1c1a019d1ef210a05ec1b7811b28d64a22017c04b1701000e0128007001a007408b81f903ea07b40018da30f42) (q (ReplayFast.packedGroup 6 0x4609403985860b84180884f25a253a427d92d51ebe18a442892d90ff2533caae89fb0bce156434980390fbe030405e80730db217943e1406d891a10ba035c76d0f4e1102034c76d0f521102030cb151b4e368c02fc3471815015e4af8001158901561a7836480a711043b687b080930b0c166833c808b136c20294c50d4e182c0b8404389f614e201fc0f50192035c145906a807b1394002403599c204bc622402f856e0b94277828e804b162443240218aaa011c96d401d81463382009d1c122ee03bc814400d801a08e417581d8801b0b8416e8198800f188422c40038006000406f40038046257c22040018002008400180131aca00740038e7910022434167952f1e563552003c003001a045c583800300263594010800103da06d401280030002352c00181ed18ca000c0098d650042180400684ff0ece0b3c003800103f207d41748d5b09c2147c79585bd1202028c96a8db5170203a46ae8cc307ea0b44224948903a1007600180131aca0084000800d022e07b40da87a1003a00961248d67004a26ec01a8c62804b0b3c23c8024803b2c143d08460802700343d3800d00060084000811703f207d40f6801d005e318c6338c6f16c616d408b8ad70f3a31cc12484fb00261e340f7840912260ef44b3402f803a0b545c0851f0f3a00bc1c085f31ac616d40688b06805f1a443bc8d630b6a00bc5828d4d1ab211d4a3c94ea805f356c23a831b0e660c6420a88f4803b2e04583801d18de16d463184dd0a3e145c3ce8c73042e31a41fa8e950fee3bdc627959d0be627740f7401d9ac62c1c16a85b5003a1e746b3401d8c7a53ac0f792d3122a17cc3e683812b3a1a4435e82890e6603bc82993cf20ad000e01080070002003408b81f903ea07b4160801d000610d4017931b007a1e9c3ce8444807b012416082fd10a21fe498d84b509ba097435b809d007a1e9c57a821b0f3a2be201ec7a7007a2d0410d8044807b1b04021402f82521e9c55d8e710f3a2afa001c049000600bc01e8ba7058212d417e8ba5007e213a01ec049007a12d45d9403d89ba1adc160804b007a02742fb825c809714dc34a403d807a1e745b9403d8d821e7496d8bcc805f0b045558ab1156e137435b8aad271e12d44288ab50ff2007e36088c504b9000e02482c1000612d417e885110aa1fe43e7804b003e2bb45918ad90f4e56743ce8b2b0be60c2c597401f807a00bc00f404b8582028c35b825d093a2b64362879d165d01263ce83d8803f1e9c00f82c105ba12d417e8b4110aa1f3c2a385670c7a01163ce8b44805f137427287a708fe0fd43ce83052bbe0f6442888550a8e1fe43e7825d013a10b43bc86c1005e2be457a863d0acd00f6160886715be0bf442888550f4e1fe43e78b490b1e1e742b3863d1699000e16082df2a4212d442887f9007a097404e80450f3a1e9c160952110a21fe42c788550f9e213c96a82df000617742b3404585aa13943b284fd008a0fd496d877908920742022c0450d2a1e7465140458a6e1e74705403d8582548442782df096a00f46e6803f89fa11fc1fa879d1d2a376201ecc810a6e1e746f7401d858200840038001001a045c0f6801d09be0c14aef88510ff24b64a67871d013a144c01e852915da218c98d8cd2803b00046eb800103da07d40fc800d022e001c010801d022e2cea00ec2c104be0bf442887f904ba027c050809d09ba1adc2c7884f263600fc0228537003a394c67e92db0d761eba022c00f197100fe01f825f05824c6c26e86b705fa21443fc858f10aa1f3c96c876709fe01140248723097213847098ce513920fd416882870892074423f83f528523c0ca4440458c6a01142da80498f423892022c663077a199a01fc045177a137caef893b16da00fc9bf404585ba11a2010c1f91ac200040fc8dd3000e0084006811703ea07b40d384dd0d6e33843d382c1060621443fc825d013a154c14384a30d8212ba021c55309460a1a010c00103f2374c003800d022e07b40108b0d16a2069c16084db097e338417e88510ff2097401fc09d007900864f281f903da003408b800100420ba46e984dd0d6e338416080070606213c42892d50ff25624a8e825d013a00f472680331c7900f616894c70ab61a444b6403390c63882010cae318da32cc16f82c105fa12d498d8851193a218c65340078002003408b81f903da072c0038dd300422b8c63682df0582137435b82fd19c212d498d8851193a329c270959d07ea11fc25e8cb2804300040fc80071ba6072c006811703da35840d3851f0a2e00843ce80331ba60b0426e86b70a8e0c0c670884f10a2567496a87f911ba5624a8e83b11c5a103471f403389ba1adc25a8ce12b3a2cfa010c00d03da07e408b80010396001c6b0851f034e2cdc182884f25aa562418288510ff2374c2a3825d1c420c7430783c10042237418d80f120bd00864318e0e800f07240e181cb0002003408b81f503da147c28e8517000e00840198d4a806b18f4a7592d3292a015c489403385ba0b0418188510ff254740198ab1164600d459687a707021e74ace92a513a2111201ac2dd05820c0c42887f92a3a2c8c42792d1097e137c43184bd15da2c942629453165e1e844938b2b15fa15c42da846f02b900ce16e82c1060621443fc951d109e4b4496a958929d600cc6e68dcf10c6375a019c79d1bb1) (ReplayFast.packedGroup 6 0x81c30e81bd026217e4444403daaba24243e7803d1ac500660008d650032300c30182711ba5023e86692a9077a4a3a014c0292105020e02b8422810357fc619407d84f6248203dc109024a1cc2030c56500c101e6273889880ab00fc030848d28cd01268638fed02264322012c589004a076c46a40458e46193c06396071662286401c403d8212198a014d075077a3fc2011c0cd00de254a010c057021619f483d40178eda003c000800303e2020c07e8023002e0b4c3b282090042285c427885125aa4b443fc951d007a567c3c594e901761b4431a8029010217840a484c50452193201ec06b0eca2cc459c8ab32b3a39c42f98b3301d20122010c08301fa2cf416081f100060b7ca90884f10a2214c96a87f90f9a36d4a8e876505a6059407e8e151c1600f4360802101b900f617780fd00d605640228e43179216d402a80fb007a1a442f0872d03ce1b444c74055814e1c340034045ab3a1b044e38006804730ac16082e10606213c42887f92a3a2b2496892d51b6a567c3c58c1f02c23082007c00f03e207cc00180011ba6008c6238c0305820112011c00f03e6374caca8003010607c401182bf008a2d44a90884f10a21fe496a82df1b6a54747268e3d09fa11fc1fa81b302063a5472d4045810603f43b28305129e213c96a92d1008a2d4c5ec8e3f263656743608e4f0be6155427e83f501d20f2a022c0fd00d6005c1048045167e024cacf878b29d202ec36886350052087c393404580d6005c3b282092b3a17cc3098045169e2ae473880e9168e012627e83f507960232022d59f0f1602ec3688029020d008e0f98d60801f020c0f881f303a60004011800f009235945c48b0d01fa362c27d82ed00d6361c169876504123bbc3fb92d525a204343c5968b29d202ec3688d770c6a0112024c00103a607cc0418023001e012402980fd0abe2d4a029c55f16a1012600081d303e6020c0118079001d01160ac80810566132407485f30be200f2007cc4718062b3407e82df09ba0b0462485472a4213ec03e884f0c521544047800e804700040118d6517f60b4c3b281f117021814074819f1425008e011852d0089003604d800c808b020c0e98001008a1a545644045800203f46154023800200162968c28800711040118001000a000c12881f3047a0b740249536805f4b7c11f4005800a07ec06a400d821219a2002c24f001a000406a81f3023201141f580530cfa16ac475807b00aa02fc0028287005d015603d80bf000a098c017c02f00aa0c14428860f092901ee0028d6507de187c1a4404581aa014c273867d0cf616ac475930707a218e41af807b093200fa006c04501ae0004127811901060034220804900460bfc428844107ae037c27783ea808b035419b8215000a00040f98045048a1e7c00681190046032c1d5831707be0edc1e784df0746156ca6394ef0aa206942ac85fd0dd21a0422740cb800a0bc43cf800d04aa0b0418188530fe2215441388510ff21aec13d84df0ab6533c2f9809d047e04b4755842f07aa117c247802f00de060ca5380f6808b00040658441009201141e283cf0d4e1e7c1d140458002110402481f30f3e034c022830f0d4e0aaa022c38b08020bfc42a882710a24b643fc84410d4e01140b883b5037e137caae84b32cf601bc07240cb83e60b2c1e3837f02a6032c0ff879f03b104d633793d68267465c058927c80af11ec02b412b86f6015a093c46d00ad04962358056823b0dbc02b411b8686015a089c38900ad04461c38056821f0e0c02b410b8b72015a084c5b300ad036e1b780da82071404092402580b20092080cc6105c500f601e834a81fb1e7400240fb807a583207ac059004a207446881db0b12179432240ed8022092a06bc7a10f3e0356001825081a3500c1fa89bc819f00040fe40cd88e6015a064c5930cad030e1d98358818303549a840bda7a64cb405a8149074a265401681b1260502d64e3870d0d0e53e41d380dc814f087c00340a184a61c6407680ef2011027e4dc814501da03c480e4027804e0e7c02b409b87b6015a049cd6d1c5a38fc7388e3a81230ef4914408d8ef21552042c9b10c61020e08b800303e6094203cc2e12bfd01be0378056807f0e7401f805680e30eec85b83b9217101861cc81f700ad017e27384df25b212f4aae84c10579015e6a0816b00e21e8c02b810900be06d43ce806080e301e46d4405780f2015c36e816a80af05ac3d184251636015c3ce8b1c80bf01e4038816b0f3a017c0008c1080bf05ac3d1805f0002303a02fc4250002017c562408183c24bba03cc0790002302a03cc42505c205acab9884f25a201e46d294b301062c546cf84fd1d2a0fd4040408385c255cc42792d100f23694a59816b1b3e11fc040c4b51b3901e603c82e10de205ac3d38da680f301e404087a902d50206041816b0102045c58e4081810605ac04080790f560b0c1708da52c0e0c04428816b022e218c58b4083810605ac040807902ce02143d58da4810b0b8425a89f30071020e040816b09fa0b8425a8739030e36ca040c16b00f2045c3d58da501022c744b98b188103369410b8dbb13ee00e203cc16b00f236947388db709fa0b8425a87391b5e213c23f83f51d2a045c58d407980f2371c3d3816a80f30b0c2128b1b00f24c6c6db40798586109458d816b02ce36bc2e9951880e3)))) (q (q (ReplayFast.packedGroup 6 0x1b40178047031a0004317924b009b00bc03680d5002a01ac0048435000200640d6966f038e4b544278a16808f0004317909d232e46841de81ad00aa374a020c02f086a035400480c5024e011c01f80730082062c9a2800100d618bc18d8dd3086a0354039801500120314036802f024e011c020818d000201ac317923d009a06b402ac65d25a50136061907c808f0cec013859506ba463c8cb812b203d00be06a80150012031421a80730002000c017848d0d7602ac03c8327024e011c1a080b12d2204cc80f8111233d011e19381270662123435d80ab113e01ac21a80550082038c0c680e100c60914228804d008e01848399293242249f489190c700de0222030d233023604747ff904120fe10cc7f74047826a16441534041a326465c08e901e806f12441cb402f80060054271806d01aa01ac00480c500e6000401784910082011c194832b006e00fc2ea85cb027e01841e980f30e9203241d2813c80c300fc035862b0eae0284ad280971316145c1e540378006000403980d50012031400a806d005e01ac023838f0652010424884e3086a03b403083d309920e9403b8eab03e209fc7e180a1044a053c01b4077886a4cac06284f900fa02848d9819d2b4a033c99682a300ee5a1203ec0c509f209fc13d80772d0a032c81880b901b211943308d6c80ef0b7c0494061886a4cac0358413026a18ac99685eb2b4a028413f80cf11d207a43a693cc808f12441e89325004e14d408a404181aa000c00080730012031400a806d005e124421a83fd002a000c21a807303164dec06a818d00020024062806d005e12440208eab03e209243298db500ee4b544ee884f11ed010600a8003086a01cc0c5937b01aa0634071820900020024062806d005e1244a03804100fa00fa020c29b01c60d7c995826e805f0eb40358435008e50dc020818b031a4dec017404787a24c942098535074a090c03081488083049c21a9437015e4f44008804711da03940209193203e439c08d80da80831d6c02040e5a32e1d6c2e240af80d602bc0f59196815f01ac05781eb233d02be08881eb203d01b606b80d48047408c8cd8023022204744378be92329008e8c8919b0256408a00ac0af0012000406a806d002a1eb406284f901ae09244ee92d313fe008a061c11d250502be000800900da0054167931b01aa035c0f88001001201b400a80c509f202bc06284f900020bb42d1880525b227fc670889d17c902be0118b8f181204bc26f839b13fd01b600187a701a9008e06b8cc8802b3594073931a8013035421a80730006005403580950046002404e80a51662138435d80d71cd20fe403680af04f60c142b9884f25a206dc039800109be156c2f980f3018501b6039827f047e065c05080b1007d00260368073000200240f880e480db0004ae5807300da2cc47de951880db0004ae5807301ae0c1442887f904ba533c5968b5901be0b84093806c80130004039800300121fe442880f880130004ae58073299e04145a88ae7093a035c00440238002572c0398003091a124459880a52a321fe4428802301ca07c407cc0f915a2285c3d08b5881f358fc3d0967881cb2af455c8431155102be0398001013a029459886bb25d902560398b06802b03540398015166201ac26c846500e6000404a951d1002243407286b7063e02bc1488ad1025e0b9a072cce115ee227456040af89b2119403986b7063e0d6a04ac07300022c345618aeb0eee359200ac43500e60004001848d01ae03940a380fb002a049c04a87a72b9602bc03780f9161a2b0c5758d650c060a3207cc0f901462be46708af71582040e17086f081f303e43f787f10ff2214ca6782fd05c22d62057caaf155a57ac55e4095886a039407d80150006123400080950f4e104a04ad54d048600fa036c06f10810056001848d00da1e9c00a406d8b9e0c8a00ac003091a00040a38073002a1aa403683210c56075c04a83270186594499580b915650256001848d07e101b629d831500e60004061862f0e9a1d240b78ab2802b000416b8003091a051c067807300da0cbc19380150c5e1dac0d785f12cc202bc08181e5012901b6001848d00da006ca7f401580061234000862b1e62051c06780d700e6041c0a4801502d2040a00ac1d70186051c1408015126a042a083c00100e6000c2468f310186051c29e845107ee0a042fd801b11ce041a085c1a31565041eb508ab281f7000c07d80e50f4e035c9868003019e079c2468001028e01cc98783710207030c55996a10eae02e207dc0e501ae10d487a93110006123401f40e580d607c406b865303e2035c001848d086a01cc00080e50d4218bc0618141255e422492d80ef04fa038c8d240e5824e03940f8807302810396926907f2526066c08892aa81ab03540398b3881bf0004001848b062503560948d6281a730841a38e12819b3854a758c8c81270b0404940cba2fa40840bd91828103000404040bf80fe2fea053cb5d18060c24602405380a6311a04dd2a32572043c9584087810e4902049d36702d9024603980010032030c16082df0606213c42892d50ff257640864087a0aa04ac9164073822e000a038d5a91c2501661dd809100e1002e15f81a10c7a1d8c16e9573109e2144968882d10e220a43c481df03ba163402c811f294620c440d881d0d064fb4043800b00e6) (q (ReplayFast.packedGroup 6 0x12e01580030f4e005603980151ac500ae001801d0f4e014c025884f11e600ac1828d628097000c00e804109fa014c1fa879d00e6012c01588fb0fa60c145838e951acd012e001804109fa0fd43ce87a700e6012a029d583064e1de49f2404b96723a54713402b803a0fd400184e50eca003c02084fd00ae0424398873300561b44348959d01a21554018cfb5079500ae1fa80530e610076001879d008213f4039801d07ea00ac01883050096213a029c7330da21a4428a875e8097376474a8b20806301cc015801d07ea000c3ce804109fa00045828d591d2a1fdc11a402b803a00ac001879d1ace007401583f50006010427e807300623bbc3fb8e95160d00c600e805300570fd4001879d001e010427e8073000214b426e83052bbe213c42887f904ba027496d86c117d63a54560401d803a137400e84d91b990076018804b1a9600c4025800100e6003c001879d0f4e010427e82c1018e305423e801d0bf217fc015894f166100ae182884f25a21d8cada840d29d21e2c09080750c7600aa025c00100e6003c001879d0c0a016c4a78b31009630d202dc00f0c0a014e0008bfa806300c46a5803100061e743d3804109fa01cc0008d671ab62fec5838235009e1fdc3fd807f014a103444683af218d013e6b184751ab500d605f90ce80630004018403380ae042492580a9255100c618288510ff20b0401895191b9900c6149801f929e307a00ec0c7096a379200dc0732a322cc4acf8e0a802745b4075919e801f35841608073001e035c020800309fa004c27083f50f4e006ca90884f10a23a542a68e5a80372d4c5a8842b2c7d004e00082c100e6003c06b80030f4e004c5988b53100e2d42009d52105be21443fc951d1c7a137c2b7400f803a358418288530f9a1fc4020800f07ea000c0098ce109fa007c02b886d01761d7ca5586d10b3e1cbc99b869100364b6a00fc01d060a21443fc8001001e338402080a304ba374c21083128027000c270807319c200040058035188a361c5a78179057e577c14482c9093a091c009401d801e3384039801d1c76361c1e18b4e803b003c00e80b30082007c84d901121ba45ac8ac8031009e0a241418123031e05e4122916d229a0efc2c191ec803f11d4702400f801e0fd40208003000201cc6b0801f00a61b0c0d9815b09fa00ccace86c10be6023405583cb01fe03a405b802d001626c402b85bf1f4604447da4033801e000c6b0830500662142029c3f509c2374c02d83050856014a02dd59d0d82488a00fc0730082000c000830510a21fe402d8dd310c6007c029405b84060c4a007c05f019e003c4a78e04801f01cc0008d871ada016ca97800e80bf01cc0f884b080b72c346018d6d0532341a02ac2ff10a21fe401e404d84f227248e181e3019d011e99285e90329010628f8002807b54745d9403797f6359c58386030b7a059c0528d5a805f000c24284fd000200bc6b3879d1aca037c2778d4a805f0fd43c08e950f5e1fdc210823480332fec6ad82991a01002e6b18003001600bc00c87a30016387a017c073157607ec5a740198016006427d82df0012000c182884f25aa4b44086878b01761b445dd81fb1c961d7c25a8e3a803339640fd8bdc802b2ce43dd8e06801b0024708400b802a000c005879d0002309c4af8e24801701cc000800d15ca2b3c0058b56801b0c1442792d10cb200640068cb680334b44a758c92802b07c45dd400d9c3e53ac71340098012000c3d1800d002a0b0c98d802f001207cc001843500e600041ec8019096a57fc17e8b31088a214428f805e802b00dc017800d001207cc03982c1007a0f6417e884f00824b4400a404180d2002201ec0090f46000a01bc129001900be00187ab001100665678e7115a500565ac94d716a900360068095001207cc0008003002a2fec3d180c5049235cc2688f36802b00240348d65012a0bb400684071ab5003604a800d042e000c00480150f52359200ac00d012a00240f981fb000600043d18c09002a13bc24584a51ab1005623780c504922e3c79b806f1fa9003600480030f56358a004c009001a39c410b8094801b003404a800d0032000400a807300472cec4af8ac8803301cc59b400d82523584006800117f600546b2889d12024b54ac48c64801b008c00a8d65018a13e4004846f000207c4006801918122e3c44e89070fe2037c03780f6803300546b280010032180c5fd4019800613fc00a8d6500121c8caae890701be1f3401e863505ee1b4403d400d83e2359400080030c5e0064aae890112164b54183937502c6352c27f955d12160c1c48487cf0e4613bc0068bed014e122c31a91a1124a492a011c0151aca0b3c00482b51ab50056004801501fa008c10b8d668047025400ac00905824c6c03995a901fa2cf2004c04d01aa000c01b8491091a000400a806b005e18bc00480c5086a01cc011818b031a0ce40434037808e000c020802f00da035400a800900e60004026806b0c5e085406284f9086a017401b90231df603c48c5913f04fe09ec11782330456088c067917f234e07840e98561230a016c0bd85392d0900de0c5818d006e019405893db0132015401393ff047e17ec46e4055871e53fa01bc0e3041206340c58037007e15a42ea92e1067e033c35d82ef047e4f6c031873d04dd011e21a80d500e6005400480c500d6) (ReplayFast.packedGroup 5 0x1c037817501b240c4010810f208600a484281db1909001e00281fb03e6000c020867d007e51ac33a87ab0cb200040058057026e006400d8111000e3ffa00dd12b004a486a00cc03f28d6009c75580492422022c89181db03762d6a007c041000600143d481f303f6000433d867d004e00fc755946b01722e045d1830510a21fe401e886305262d82003cfef2da64102002c0030a3a001c007804100e60004001800507ea008c02380f3026a006406b801b006e359200dc007001e253c00d4019800e003c3d789c900e6000400d804f129e00645834023800e003c0208073000218bc019801b0046035c017804e804700acae595190ff22004428890d2a423cac6b2401daa5e3532002c01d00460004003862f001e0104039804f006600c4002801b005f11d44a78bfb04e200d2002c00100e6003c00380030066013c01d8109000a2fec0178b06800b0c144288863000900ee020803f004e0004003862f0f5e01cc04780290076015c07880ef06a20cbc04891a322de017499986c90c6250c40264031800201cc0078007000600cc027862f0f5e010427e85a70062015c23a801b009615a4293944708aa114c05d86d101921d140cb80530e5a1a4496d809d012248dc7b0905523fa04e48e2405391ea23ec3fc88630fa608d447b8b3a809701641f8855510864d6a018c031063500ce6eb8c1516420d1c6a540318f0215a4293944708a61e3c064874502f249348fc910f01ea492a011c007003a1ebc001800f008213f40398001008e013c02580230ad2149c22987450b323d5c1d2839480470004039800f000e00c40198022806301040078007000201cc001804f0096011c3d7876709fa35945fd952f0c0600c400d4033801e001c0008073009e0b7c0294031864e00cc084803080a70c1442987cd10a2000400182c10082003c003804b008e13f4039894f00360c9c1998863021241ec92487330ffe01bc34886d1177a52140428456809f389459c8c27068e358a025c00100ae11d4189801a808f009c02383d0803b035c0008073001e001c001802b09fa010400e801b2b96012c6b281571c51012e431871b006d00ae59d8ac9167a040c583401dab96546400e880116762b24486889c803b572ca8c87f70ff23a5442895211acd006e03980011c12356c5988347183d001e0158041000613f400e879d0f4e13940398001000e013c6ad8bfb160e359c2c080a509b21fdc3fd840d111a0e84255814a800f000c025802b008213f400e879d001e01cc1608305109e214496a92d10ff2006c05d894f1662382c29b84fb284653a41058e951916348c31a86d107f603cc9778169000d))) (q (ReplayFast.packedGroup 4 0x1e8c3d5867b0cfa0f4c31c83d1007e132426383a51f8651ac00d80072a1a0ca4acb8351029202f401682fb050e0404ae78067057601545c040078036000c00280410cfa00fc33d87a90f5607ec00c82870026004499b87152c12005400580070106026c02887252551005600d8005000601043d58014802701040018005001e1eac0fd8019050e006c0f9867d007e51ac000867b07a23aac271863928ce037429893372b4a027c0098007002b01bc0108014802702e4041801320f9006e0078003000a138c02084fd0cf60f4c1d284c907a218e407987ab03f64c1c198833300320a1c05a80dd02921c5422b4019800a07ec0f980030082003c33e803f28d619ec1e887ab00ce002c00380572495003e0208003000a1ea40f981fb001e17cc00c801b0f5619d433e8027007e565c196832f28d60d4400e806717020c144288863177900761448287018200b41d481490e1a589200dc003000a1eac0078003000a1ea40f980730002006c00e801f04be12d4040401f801e0004305801e803b00140f980030f520004039800f0036144c011801d096a3782011c4b51bc50076039800500061ea43d180448037359400d860b003a355200dcbfd2a5e3012009c1110025006600281fb03e6000c020867d007e51ac00080271d5619d43d5800f0be6) (q (ReplayFast.packedGroup 3 0x14599800700160034002800900e600040f988670582385417e884f0ec601c40908038801b01a4000400b8016000c3d58000801700140064001800e0024002800b0002003c4af8e12800303f4000800b8012001470740018012001470a800100e600240028007001e0044708800b166601cc0048005000e000416088cb05fa213c96894e90c6a1e2c36892d52b3e02ec021800f10aa209caff8d25019a373c97781f1002e0544056400b9196002a008c0730012001400380011196003c035800b81a6002a007c001000a0024610400b8de22d2a003c00500123572002c0730002000c27e8041000a07ec0f9800f09c6) (ReplayFast.packedGroup 0 0x2000c3d180730012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36053 : (runProg 6 (evenMask 217) (s36053,get4 s36053 0) p36053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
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
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h64 h72 h76 h80 h88 h103 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36053 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,(R (R Z6742 u68 68) u71 71),(R u1 Z3 1)⟩,⟨(R u29 Z1255 29),Z4579,(R Z7585 u28 28),(R u29 Z1255 29)⟩,⟨Z2133,(R Z5459 u96 96),Z2133,Z2133⟩,⟨Z2748,(R (R Z5817 u39 39) u103 103),Z2748,Z2748⟩⟩,⟨⟨(R Z270 u8 8),Z3690,(R Z6866 u68 68),(R Z270 u8 8)⟩,⟨(R (R Z1460 u76 76) u96 96),Z4682,Z7776,(R (R Z1460 u76 76) u96 96)⟩,⟨Z2270,Z5553,Z2270,Z2270⟩,⟨(R u49 Z2895 49),(R Z6002 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3873,(R Z7098 u71 71),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5256,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2420 109),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3032,Z6286,Z3032,Z3032⟩⟩,⟨⟨Z1005,Z4364,Z7325,Z1005⟩,⟨Z1834,(R (R (R Z5365 u39 39) u96 96) u103 103),Z1834,Z1834⟩,⟨(R u49 Z2578 49),(R Z5744 u96 96),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3211,Z6550,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,(R Z6773 u68 68),(R u65 Z27 65)⟩,⟨Z1335,Z4599,Z7619,Z1335⟩,⟨Z2178,(R (R Z5482 u39 39) u103 103),Z2178,Z2178⟩,⟨Z2777,(R (R Z5833 u39 39) u103 103),Z2777,Z2777⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3739,(R (R Z6948 u28 28) u70 70),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1487 93),Z4722,(R Z7808 u104 104),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z5570,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2967,(R (R Z6058 u28 28) u70 70),Z2967,Z2967⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4196,(R Z7143 u71 71),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,(R (R Z5277 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u49 Z2490 49),Z5679,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3051,Z6388,Z3051,Z3051⟩⟩,⟨⟨(R u29 Z1044 29),Z4454,Z7378,(R u29 Z1044 29)⟩,⟨Z1871,Z5381,Z1871,Z1871⟩,⟨(R u113 Z2616 113),(R (R Z5763 u39 39) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R u128 Z3296 128),Z6596,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R Z6811 u68 68),(R u1 Z44 1)⟩,⟨Z1358,(R (R Z4630 u39 39) u103 103),(R (R Z7707 u28 28) u104 104),Z1358⟩,⟨Z2212,Z5501,Z2212,Z2212⟩,⟨Z2805,Z5850,Z2805,Z2805⟩⟩,⟨⟨(R u12 Z517 12),Z3795,(R (R Z7001 u70 70) u104 104),(R u12 Z517 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5209,Z7846,(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2322 109),(R Z5599 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2991,(R Z6132 u71 71),Z2991,Z2991⟩⟩,⟨⟨Z924,Z4246,Z7202,Z924⟩,⟨Z1765,Z5295,Z1765,Z1765⟩,⟨(R u113 Z2514 113),(R (R (R Z5709 u39 39) u96 96) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 Z3085 128),Z6432,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4520 u96 96),(R Z7515 u28 28),(R Z1119 u24 24)⟩,⟨Z1943,Z5398,Z1943,Z1943⟩,⟨Z2652,Z5780,Z2652,Z2652⟩,⟨Z3321,Z6648,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R Z6841 u68 68),(R u1 Z104 1)⟩,⟨Z1395,Z4651,(R Z7727 u28 28),Z1395⟩,⟨Z2243,Z5531,Z2243,Z2243⟩,⟨Z2852,(R (R Z5958 u68 68) u71 71),Z2852,Z2852⟩⟩,⟨⟨(R Z560 u76 76),Z3843,(R Z7054 u71 71),(R Z560 u76 76)⟩,⟨(R u29 Z1557 29),Z5230,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2356 109),(R (R Z5628 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3009,Z6212,Z3009,Z3009⟩⟩,⟨⟨Z967,Z4320,(R Z7245 u28 28),Z967⟩,⟨Z1818,Z5325,Z1818,Z1818⟩,⟨(R u49 Z2531 49),(R (R (R Z5728 u39 39) u96 96) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6515 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u88 Z1175 88),(R Z4550 u96 96),(R Z7542 u104 104),(R u88 Z1175 88)⟩,⟨(R Z2051 u39 39),(R (R Z5423 u39 39) u103 103),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2680,Z5799,Z2680,Z2680⟩,⟨Z3372,(R (R (R Z6713 u68 68) u70 70) u71 71),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3465,(R (R Z6753 u28 28) u68 68),(R u1 Z11 1)⟩,⟨(R u93 Z1281 93),Z4584,(R Z7597 u104 104),(R u93 Z1281 93)⟩,⟨Z2151,(R Z5463 u96 96),Z2151,Z2151⟩,⟨Z2752,(R (R Z5821 u39 39) u103 103),Z2752,Z2752⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3704,(R Z6874 u68 68),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R Z1465 u76 76) u96 96),Z4687,Z7783,(R (R Z1465 u76 76) u96 96)⟩,⟨Z2276,Z5558,Z2276,Z2276⟩,⟨(R u113 Z2928 113),(R Z6010 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,Z3877,(R Z7104 u71 71),Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5261 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2440,(R Z5660 u96 96),Z2440,Z2440⟩,⟨Z3037,(R Z6360 u28 28),Z3037,Z3037⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (R Z4390 u39 39) u103 103),(R Z7346 u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1838,(R Z5369 u96 96),Z1838,Z1838⟩,⟨(R u49 Z2588 49),(R Z5748 u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3233 u64 64),Z6560,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,(R (R Z6795 u28 28) u68 68),(R u65 Z31 65)⟩,⟨Z1344,Z4610,(R (R Z7689 u28 28) u104 104),Z1344⟩,⟨Z2183,(R (R Z5486 u39 39) u103 103),Z2183,Z2183⟩,⟨Z2781,(R (R Z5837 u39 39) u103 103),Z2781,Z2781⟩⟩,⟨⟨(R u14 Z478 14),Z3759,(R Z6953 u70 70),(R u14 Z478 14)⟩,⟨(R u93 Z1491 93),Z5193,Z7818,(R u93 Z1491 93)⟩,⟨(R u45 Z2304 45),Z5574,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2975,(R Z6074 u70 70),Z2975,Z2975⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4210 u96 96),(R (R Z7150 u71 71) u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,Z5281,Z1750,Z1750⟩,⟨(R u49 Z2497 49),(R (R Z5683 u39 39) u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3060,Z6396,Z3060,Z3060⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4472 u96 96),Z7390,(R u93 Z1076 93)⟩,⟨(R u109 Z1917 109),Z5385,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2635,(R (R Z5767 u39 39) u103 103),Z2635,Z2635⟩,⟨(R u128 Z3304 128),(R Z6608 u104 104),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R Z6815 u68 68),(R u65 Z71 65)⟩,⟨Z1378,(R (R Z4634 u39 39) u103 103),(R Z7712 u28 28),Z1378⟩,⟨Z2224,Z5505,Z2224,Z2224⟩,⟨Z2828,Z5854,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z521 12),Z3811,(R (R Z7010 u70 70) u104 104),(R u12 Z521 12)⟩,⟨(R u29 Z1507 29),(R (R Z5214 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),(R Z5607 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2995,Z6170,Z2995,Z2995⟩⟩,⟨⟨Z931,Z4277,(R Z7216 u28 28),Z931⟩,⟨(R Z1788 u39 39),Z5300,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2518 113),(R Z5716 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u128 Z3089 128),Z6440,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u88 Z1132 88),(R (R (R Z4524 u39 39) u96 96) u103 103),(R Z7519 u28 28),(R u88 Z1132 88)⟩,⟨Z1956,Z5402,Z1956,Z1956⟩,⟨Z2660,Z5787,Z2660,Z2660⟩,⟨Z3328,Z6660,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3642,(R (R Z6848 u68 68) u104 104),(R (R Z139 u68 68) u71 71)⟩,⟨Z1405,Z4658,Z7734,Z1405⟩,⟨(R u12 Z2249 12),(R Z5536 u96 96),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z5974 u68 68),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z564,Z3850,(R Z7062 u71 71),Z564⟩,⟨(R u29 Z1567 29),Z5234,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2361 109),Z5634,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3016,Z6224,Z3016,Z3016⟩⟩,⟨⟨Z980,(R Z4328 u96 96),(R Z7257 u104 104),Z980⟩,⟨Z1822,Z5338,Z1822,Z1822⟩,⟨(R u113 Z2551 113),(R Z5732 u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6522 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z1200 u71 71),Z4556,Z7547,(R Z1200 u71 71)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5441,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u113 Z2713 113),Z5803,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3382,(R (R Z6721 u68 68) u70 70),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R Z6757 u68 68),(R u65 Z19 65)⟩,⟨(R u93 Z1299 93),(R (R Z4589 u39 39) u103 103),(R Z7605 u104 104),(R u93 Z1299 93)⟩,⟨Z2158,Z5471,Z2158,Z2158⟩,⟨Z2763,(R (R Z5825 u39 39) u103 103),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z414 1),Z3716,(R (R Z6888 u70 70) u71 71),(R u1 Z414 1)⟩,⟨(R u29 Z1473 29),Z4696,(R Z7798 u104 104),(R u29 Z1473 29)⟩,⟨Z2285,(R (R Z5562 u39 39) u103 103),Z2285,Z2285⟩,⟨Z2946,(R Z6018 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z756 80),Z3881,(R (R Z7122 u28 28) u71 71),(R u80 Z756 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5266 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5666,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3043,(R Z6370 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u88 Z1022 88),(R Z4426 u96 96),Z7357,(R u88 Z1022 88)⟩,⟨Z1852,Z5373,Z1852,Z1852⟩,⟨(R u113 Z2602 113),(R (R Z5753 u39 39) u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R u128 Z3244 128),Z6574,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3555,(R Z6799 u68 68),(R u1 Z36 1)⟩,⟨Z1348,Z4620,(R (R Z7697 u28 28) u104 104),Z1348⟩,⟨Z2187,Z5490,Z2187,Z2187⟩,⟨Z2785,Z5841,Z2785,Z2785⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3763,(R Z6962 u70 70),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1495 93),Z5199,Z7824,(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z5580,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2982,(R Z6084 u70 70),Z2982,Z2982⟩⟩,⟨⟨Z901,(R (R Z4223 u39 39) u103 103),(R Z7159 u71 71),Z901⟩,⟨Z1755,(R (R Z5285 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z5688,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6414,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u93 Z1088 93),Z4498,(R Z7493 u104 104),(R u93 Z1088 93)⟩,⟨Z1928,Z5389,Z1928,Z1928⟩,⟨Z2644,Z5771,Z2644,Z2644⟩,⟨(R u128 (R Z3313 u96 96) 128),(R Z6620 u104 104),(R u128 (R Z3313 u96 96) 128),(R u128 (R Z3313 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R (R Z6832 u28 28) u68 68),(R u1 Z90 1)⟩,⟨(R Z1384 u28 28),(R (R Z4639 u39 39) u103 103),(R Z7716 u28 28),(R Z1384 u28 28)⟩,⟨Z2235,(R (R Z5513 u39 39) u103 103),Z2235,Z2235⟩,⟨(R Z2836 u103 103),Z5860,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z550,Z3821,(R Z7018 u70 70),Z550⟩,⟨(R u93 Z1531 93),Z5220,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),Z5618,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2999,(R Z6191 u28 28),Z2999,Z2999⟩⟩,⟨⟨Z936,(R (R Z4284 u39 39) u103 103),Z7223,Z936⟩,⟨Z1800,Z5308,Z1800,Z1800⟩,⟨(R u49 Z2523 49),(R Z5720 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3093,(R Z6496 u28 28),Z3093,Z3093⟩⟩,⟨⟨(R Z1146 u70 70),(R Z4530 u96 96),(R Z7531 u104 104),(R Z1146 u70 70)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5409,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2669,(R (R Z5791 u39 39) u103 103),Z2669,Z2669⟩,⟨Z3337,Z6676,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3649,(R Z6853 u68 68),(R Z164 u8 8)⟩,⟨Z1409,Z4666,(R Z7743 u104 104),Z1409⟩,⟨(R u12 Z2255 12),(R Z5540 u96 96),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u128 Z2871 128),(R (R Z5986 u28 28) u68 68),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u12 Z580 12),Z3857,(R Z7085 u71 71),(R u12 Z580 12)⟩,⟨(R u93 Z1591 93),Z5240,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2383 45),Z5641,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3020,(R Z6252 u28 28),Z3020,Z3020⟩⟩,⟨⟨Z984,Z4342,Z7279,Z984⟩,⟨Z1826,Z5349,Z1826,Z1826⟩,⟨(R u113 Z2555 113),(R Z5736 u96 96),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3180 u64 64),Z6534,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R (R Z4560 u39 39) u103 103),Z7559,(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u45 Z2095 45),Z5448,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2731,Z5807,Z2731,Z2731⟩,⟨Z3434,(R (R Z6725 u68 68) u70 70),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R Z6766 u68 68),(R u65 Z23 65)⟩,⟨Z1327,Z4593,(R Z7609 u104 104),Z1327⟩,⟨Z2170,Z5475,Z2170,Z2170⟩,⟨Z2772,(R (R Z5829 u39 39) u103 103),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z447 65),Z3724,(R Z6903 u70 70),(R u65 Z447 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4710,(R Z7803 u104 104),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2293 u76 76),Z5566,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2959,(R Z6034 u70 70),Z2959,Z2959⟩⟩,⟨⟨(R (R u80 (R (R Z826 u76 76) u78 78) 80) u96 96),Z3885,(R (R Z7137 u71 71) u104 104),(R (R u80 (R (R Z826 u76 76) u78 78) 80) u96 96)⟩,⟨Z1712,Z5271,Z1712,Z1712⟩,⟨(R u128 Z2473 128),Z5674,(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨Z3047,Z6380,Z3047,Z3047⟩⟩,⟨⟨Z1030,(R (R Z4439 u39 39) u103 103),(R Z7371 u104 104),Z1030⟩,⟨(R (R Z1867 u68 68) u104 104),Z5377,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2612 113),Z5759,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R u128 Z3291 128),Z6582,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R (R Z6807 u28 28) u68 68),(R u1 Z40 1)⟩,⟨Z1354,(R (R Z4625 u39 39) u103 103),(R Z7701 u28 28),Z1354⟩,⟨Z2198,Z5496,Z2198,Z2198⟩,⟨Z2791,Z5846,Z2791,Z2791⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3771,(R (R (R Z6984 u28 28) u70 70) u104 104),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1499 93),Z5204,Z7834,(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),Z5586,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2987,(R Z6114 u71 71),Z2987,Z2987⟩⟩,⟨⟨Z907,Z4230,Z7175,Z907⟩,⟨Z1760,(R (R Z5289 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u113 Z2510 113),Z5699,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3081,Z6424,Z3081,Z3081⟩⟩,⟨⟨Z1105,(R Z4516 u96 96),Z7497,Z1105⟩,⟨Z1936,(R (R Z5393 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2648,Z5776,Z2648,Z2648⟩,⟨Z3317,Z6634,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R (R Z6836 u28 28) u68 68),(R u1 Z100 1)⟩,⟨Z1389,(R (R Z4644 u39 39) u103 103),(R Z7721 u28 28),Z1389⟩,⟨Z2239,(R (R Z5524 u39 39) u103 103),Z2239,Z2239⟩,⟨Z2840,Z5870,Z2840,Z2840⟩⟩,⟨⟨Z556,Z3827,(R Z7040 u71 71),Z556⟩,⟨Z1553,Z5226,Z1553,Z1553⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5624,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3004,(R Z6202 u104 104),Z3004,Z3004⟩⟩,⟨⟨Z957,Z4304,(R Z7241 u28 28),Z957⟩,⟨(R Z1813 u103 103),Z5312,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2527 49),(R Z5724 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u128 Z3097 128),(R Z6508 u28 28),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z1164,(R Z4540 u96 96),Z7536,Z1164⟩,⟨Z2041,Z5414,Z2041,Z2041⟩,⟨Z2676,(R (R Z5795 u39 39) u103 103),Z2676,Z2676⟩,⟨Z3353,Z6690,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),Z3672,(R (R Z6860 u68 68) u104 104),(R u14 Z255 14)⟩,⟨Z1441,Z4676,Z7750,Z1441⟩,⟨(R u12 Z2261 12),Z5549,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u88 Z2879 88),(R Z5994 u68 68),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3861,(R Z7089 u71 71),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1595 93),Z5246,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2395 45),Z5646,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3028,Z6274,Z3028,Z3028⟩⟩,⟨⟨Z989,Z4352,Z7311,Z989⟩,⟨Z1830,Z5356,Z1830,Z1830⟩,⟨Z2574,(R Z5740 u96 96),Z2574,Z2574⟩,⟨(R u128 Z3195 128),Z6542,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z4567,(R Z7581 u28 28),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u109 Z2116 109),(R Z5455 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2738,Z5813,Z2738,Z2738⟩,⟨Z3452,(R (R Z6738 u68 68) u71 71),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R (R Z6744 u68 68) u71 71),(R u1 Z4 1)⟩,⟨(R u29 Z1260 29),Z4580,(R Z7586 u28 28),(R u29 Z1260 29)⟩,⟨Z2136,(R Z5460 u96 96),Z2136,Z2136⟩,⟨Z2749,(R (R Z5818 u39 39) u103 103),Z2749,Z2749⟩⟩,⟨⟨Z314,Z3691,(R Z6869 u68 68),Z314⟩,⟨(R (R Z1462 u76 76) u96 96),Z4683,Z7777,(R (R Z1462 u76 76) u96 96)⟩,⟨Z2271,Z5554,Z2271,Z2271⟩,⟨(R u49 Z2908 49),(R Z6004 u68 68),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3874,(R (R Z7099 u71 71) u104 104),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5257,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2421 109),(R Z5657 u96 96),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3033,Z6350,Z3033,Z3033⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4366,Z7326,(R (R Z1010 u24 24) u28 28)⟩,⟨Z1835,(R Z5366 u96 96),Z1835,Z1835⟩,⟨(R u49 Z2579 49),(R Z5745 u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3228,Z6552,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,(R Z6774 u68 68),(R u65 Z28 65)⟩,⟨Z1336,Z4602,Z7625,Z1336⟩,⟨Z2179,(R (R Z5483 u39 39) u103 103),Z2179,Z2179⟩,⟨Z2778,(R (R Z5834 u39 39) u103 103),Z2778,Z2778⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3741,(R Z6949 u70 70),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1488 93),Z4726,(R Z7809 u104 104),(R u93 Z1488 93)⟩,⟨(R u45 Z2300 45),Z5571,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2968,(R (R Z6060 u28 28) u70 70),Z2968,Z2968⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4198,(R (R Z7145 u71 71) u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,Z5278,Z1736,Z1736⟩,⟨(R u49 Z2492 49),(R (R Z5680 u39 39) u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3052,Z6390,Z3052,Z3052⟩⟩,⟨⟨(R u29 Z1051 29),Z4458,Z7383,(R u29 Z1051 29)⟩,⟨(R Z1894 u39 39),(R (R Z5382 u39 39) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2617 113),(R (R Z5764 u39 39) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R u128 Z3298 128),(R Z6602 u104 104),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R Z6812 u68 68),(R u1 Z45 1)⟩,⟨Z1359,(R (R Z4631 u39 39) u103 103),(R (R Z7708 u28 28) u104 104),Z1359⟩,⟨Z2214,Z5502,Z2214,Z2214⟩,⟨(R Z2810 u39 39),Z5851,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z518 12),Z3797,(R Z7003 u70 70),(R u12 Z518 12)⟩,⟨(R u29 Z1504 29),(R Z5211 u96 96),Z7849,(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),(R (R (R Z5600 u39 39) u96 96) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2992,(R Z6148 u71 71),Z2992,Z2992⟩⟩,⟨⟨Z926,Z4250,(R Z7204 u28 28),Z926⟩,⟨Z1773,Z5296,Z1773,Z1773⟩,⟨(R u113 Z2515 113),(R Z5711 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3086,Z6434,Z3086,Z3086⟩⟩,⟨⟨(R u88 Z1122 88),(R (R (R Z4521 u39 39) u96 96) u103 103),(R Z7516 u28 28),(R u88 Z1122 88)⟩,⟨Z1945,Z5399,Z1945,Z1945⟩,⟨Z2653,Z5781,Z2653,Z2653⟩,⟨Z3325,Z6654,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R Z6842 u68 68),(R u65 Z128 65)⟩,⟨Z1396,Z4652,(R Z7728 u28 28),Z1396⟩,⟨Z2245,(R Z5533 u96 96),Z2245,Z2245⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z5960 u68 68) u71 71),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z561 u76 76),Z3845,(R Z7059 u71 71),(R Z561 u76 76)⟩,⟨(R u29 Z1564 29),Z5231,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),(R (R Z5629 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3011,Z6214,Z3011,Z3011⟩⟩,⟨⟨Z970,Z4322,(R Z7246 u28 28),Z970⟩,⟨Z1819,(R Z5329 u96 96),Z1819,Z1819⟩,⟨(R u49 Z2532 49),(R (R (R Z5729 u39 39) u96 96) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6516 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u88 Z1178 88),(R Z4551 u96 96),(R Z7543 u104 104),(R u88 Z1178 88)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5429,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2681,Z5800,Z2681,Z2681⟩,⟨Z3373,(R (R Z6714 u68 68) u70 70),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,(R Z6754 u68 68),(R u1 Z12 1)⟩,⟨(R u93 Z1286 93),Z4586,Z7599,(R u93 Z1286 93)⟩,⟨Z2152,(R (R Z5465 u39 39) u103 103),Z2152,Z2152⟩,⟨Z2754,(R (R Z5822 u39 39) u103 103),Z2754,Z2754⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3708,(R Z6876 u68 68),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1468 29),Z4690,Z7784,(R u29 Z1468 29)⟩,⟨Z2279,(R (R Z5559 u39 39) u103 103),Z2279,Z2279⟩,⟨(R u113 Z2933 113),(R Z6012 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z3878,(R Z7105 u71 71),(R (R Z745 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5263 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2457 u16 16),(R Z5661 u96 96),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3038,Z6362,Z3038,Z3038⟩⟩,⟨⟨(R u88 Z1016 88),(R (R Z4391 u39 39) u103 103),(R Z7348 u28 28),(R u88 Z1016 88)⟩,⟨Z1839,(R Z5370 u96 96),Z1839,Z1839⟩,⟨(R u49 Z2589 49),(R Z5749 u96 96),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R Z3234 u64 64),Z6564,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R Z6796 u68 68),(R u65 Z32 65)⟩,⟨Z1345,Z4612,(R Z7690 u28 28),Z1345⟩,⟨Z2184,(R (R Z5487 u39 39) u103 103),Z2184,Z2184⟩,⟨Z2782,Z5838,Z2782,Z2782⟩⟩,⟨⟨Z495,Z3760,(R Z6954 u70 70),Z495⟩,⟨(R u93 Z1492 93),Z5194,Z7819,(R u93 Z1492 93)⟩,⟨(R u45 Z2306 45),Z5575,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2976,(R Z6076 u70 70),Z2976,Z2976⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4215,(R Z7152 u71 71),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,Z5282,Z1751,Z1751⟩,⟨(R u49 Z2500 49),(R (R Z5684 u39 39) u103 103),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3066,(R Z6406 u28 28),Z3066,Z3066⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4482 u39 39) u103 103),(R Z7490 u28 28),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),Z5386,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2639,Z5768,Z2639,Z2639⟩,⟨(R u128 Z3307 128),(R Z6610 u104 104),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3596,(R (R Z6829 u28 28) u68 68),(R (R Z87 u68 68) u70 70)⟩,⟨Z1380,(R (R Z4635 u39 39) u103 103),(R Z7713 u28 28),Z1380⟩,⟨Z2225,Z5507,Z2225,Z2225⟩,⟨Z2831,Z5857,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z522 12),Z3813,(R (R Z7012 u70 70) u104 104),(R u12 Z522 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5216,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2328 109),(R (R Z5609 u39 39) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2996,Z6178,Z2996,Z2996⟩⟩,⟨⟨Z932,Z4280,Z7217,Z932⟩,⟨Z1789,Z5301,Z1789,Z1789⟩,⟨(R u113 Z2519 113),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u128 Z3090 128),Z6442,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u88 Z1134 88),(R Z4526 u96 96),(R Z7520 u28 28),(R u88 Z1134 88)⟩,⟨Z1967,Z5403,Z1967,Z1967⟩,⟨Z2662,Z5788,Z2662,Z2662⟩,⟨Z3331,Z6664,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3644,(R Z6849 u68 68),(R u12 Z149 12)⟩,⟨Z1406,Z4660,Z7735,Z1406⟩,⟨Z2250,(R Z5537 u96 96),Z2250,Z2250⟩,⟨Z2867,(R Z5976 u68 68),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z567 12),Z3854,(R Z7064 u71 71),(R u12 Z567 12)⟩,⟨(R u29 Z1568 29),(R Z5236 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2363 109),Z5635,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3017,Z6228,Z3017,Z3017⟩⟩,⟨⟨Z981,Z4336,(R Z7265 u104 104),Z981⟩,⟨Z1823,Z5342,Z1823,Z1823⟩,⟨(R u113 Z2552 113),(R Z5733 u96 96),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6524 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u88 Z1228 88),(R (R Z4557 u39 39) u103 103),Z7548,(R u88 Z1228 88)⟩,⟨(R Z2056 u8 8),Z5442,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u113 Z2714 113),Z5804,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3384,(R (R Z6722 u68 68) u70 70),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R Z6758 u68 68),(R u65 Z20 65)⟩,⟨Z1304,(R (R Z4590 u39 39) u103 103),(R Z7606 u104 104),Z1304⟩,⟨Z2159,Z5472,Z2159,Z2159⟩,⟨Z2768,(R (R Z5826 u39 39) u103 103),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),Z3718,(R (R Z6892 u70 70) u71 71),(R u65 Z434 65)⟩,⟨(R u29 Z1474 29),Z4700,(R Z7799 u104 104),(R u29 Z1474 29)⟩,⟨(R Z2290 u76 76),(R (R Z5563 u39 39) u103 103),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2947,(R Z6020 u68 68),Z2947,Z2947⟩⟩,⟨⟨(R u80 Z757 80),Z3882,(R Z7128 u71 71),(R u80 Z757 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5267 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5667,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3044,(R Z6372 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z1024,(R Z4427 u96 96),Z7363,Z1024⟩,⟨Z1858,(R (R Z5374 u39 39) u103 103),Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z5755,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R u128 Z3245 128),Z6576,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,(R Z6800 u68 68),(R u1 Z37 1)⟩,⟨Z1349,(R (R Z4622 u39 39) u103 103),(R Z7698 u28 28),Z1349⟩,⟨Z2188,Z5492,Z2188,Z2188⟩,⟨Z2786,Z5842,Z2786,Z2786⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3764,(R (R Z6963 u70 70) u104 104),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1496 93),(R (R Z5200 u39 39) u103 103),Z7825,(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),Z5582,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2984,(R Z6088 u70 70),Z2984,Z2984⟩⟩,⟨⟨Z904,(R (R Z4224 u39 39) u103 103),(R Z7161 u71 71),Z904⟩,⟨Z1756,(R (R Z5286 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z5689,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6416,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z1091,Z4502,Z7494,Z1091⟩,⟨Z1930,(R (R Z5390 u39 39) u103 103),Z1930,Z1930⟩,⟨Z2645,Z5772,Z2645,Z2645⟩,⟨(R u128 (R Z3314 u96 96) 128),(R Z6624 u104 104),(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R (R Z6833 u28 28) u68 68),(R u1 Z91 1)⟩,⟨(R Z1385 u28 28),(R (R Z4640 u39 39) u103 103),(R Z7718 u28 28),(R Z1385 u28 28)⟩,⟨Z2236,Z5516,Z2236,Z2236⟩,⟨(R Z2837 u103 103),Z5862,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z551,Z3823,(R Z7023 u70 70),Z551⟩,⟨(R u93 Z1533 93),Z5221,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2332 45),Z5619,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3000,(R Z6192 u28 28),Z3000,Z3000⟩⟩,⟨⟨Z941,Z4288,(R Z7238 u28 28),Z941⟩,⟨Z1801,Z5309,Z1801,Z1801⟩,⟨(R u49 Z2524 49),(R Z5721 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3094,(R Z6500 u28 28),Z3094,Z3094⟩⟩,⟨⟨Z1148,(R Z4531 u96 96),Z7532,Z1148⟩,⟨(R (R Z1974 u70 70) u104 104),Z5410,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2671,(R (R Z5792 u39 39) u103 103),Z2671,Z2671⟩,⟨Z3339,Z6680,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3651,(R (R Z6856 u68 68) u104 104),(R u1 Z195 1)⟩,⟨Z1410,Z4667,(R Z7745 u104 104),Z1410⟩,⟨(R u12 Z2257 12),(R Z5541 u96 96),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u88 Z2873 88),(R (R Z5988 u28 28) u68 68),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3858,(R Z7086 u71 71),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1592 93),Z5243,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2385 45),Z5642,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3021,Z6254,Z3021,Z3021⟩⟩,⟨⟨Z985,Z4344,Z7285,Z985⟩,⟨Z1827,Z5351,Z1827,Z1827⟩,⟨(R u113 Z2556 113),(R Z5737 u96 96),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3181 u64 64),Z6536,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z4561,(R Z7578 u28 28),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2107,Z5450,Z2107,Z2107⟩,⟨Z2734,Z5808,Z2734,Z2734⟩,⟨Z3436,(R (R Z6734 u68 68) u71 71),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R (R Z6768 u28 28) u68 68),(R u65 Z24 65)⟩,⟨(R Z1328 u28 28),Z4596,Z7612,(R Z1328 u28 28)⟩,⟨Z2171,Z5478,Z2171,Z2171⟩,⟨Z2774,(R (R Z5830 u39 39) u103 103),Z2774,Z2774⟩⟩,⟨⟨Z455,Z3729,(R Z6910 u70 70),Z455⟩,⟨(R u93 Z1484 93),Z4714,(R Z7804 u104 104),(R u93 Z1484 93)⟩,⟨(R Z2294 u76 76),Z5567,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2962,(R Z6036 u70 70),Z2962,Z2962⟩⟩,⟨⟨Z830,(R (R Z3943 u39 39) u103 103),(R Z7138 u71 71),Z830⟩,⟨Z1723,Z5273,Z1723,Z1723⟩,⟨(R u80 Z2474 80),Z5675,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3048,Z6382,Z3048,Z3048⟩⟩,⟨⟨(R u88 Z1033 88),Z4442,(R Z7372 u104 104),(R u88 Z1033 88)⟩,⟨(R Z1868 u68 68),Z5378,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2613 113),Z5760,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R u128 Z3292 128),Z6584,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R Z6808 u68 68),(R u1 Z41 1)⟩,⟨Z1355,(R (R Z4626 u39 39) u103 103),(R Z7702 u28 28),Z1355⟩,⟨Z2199,Z5497,Z2199,Z2199⟩,⟨Z2792,Z5847,Z2792,Z2792⟩⟩,⟨⟨Z512,Z3773,(R (R Z6986 u28 28) u70 70),Z512⟩,⟨Z1500,Z5205,Z7835,Z1500⟩,⟨(R u109 Z2319 109),(R (R Z5590 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2988,(R Z6120 u71 71),Z2988,Z2988⟩⟩,⟨⟨Z908,Z4238,(R Z7177 u28 28),Z908⟩,⟨Z1761,(R (R Z5290 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u113 Z2511 113),Z5701,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3082,Z6426,Z3082,Z3082⟩⟩,⟨⟨Z1114,(R Z4517 u96 96),(R Z7512 u28 28),Z1114⟩,⟨Z1937,(R (R Z5394 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2649,Z5777,Z2649,Z2649⟩,⟨Z3318,Z6636,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R (R Z6837 u28 28) u68 68),(R u1 Z101 1)⟩,⟨Z1391,(R (R Z4646 u39 39) u103 103),(R Z7723 u28 28),Z1391⟩,⟨Z2240,Z5525,Z2240,Z2240⟩,⟨Z2841,Z5871,Z2841,Z2841⟩⟩,⟨⟨Z557,Z3829,(R (R Z7042 u28 28) u71 71),Z557⟩,⟨(R u29 Z1554 29),(R (R Z5227 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2337 45),(R (R Z5625 u39 39) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3005,(R Z6204 u104 104),Z3005,Z3005⟩⟩,⟨⟨Z959,Z4306,(R Z7242 u28 28),Z959⟩,⟨(R Z1814 u103 103),Z5313,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2528 49),(R (R (R Z5725 u39 39) u96 96) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3098,(R Z6510 u28 28),Z3098,Z3098⟩⟩,⟨⟨Z1167,(R Z4546 u96 96),(R Z7539 u104 104),Z1167⟩,⟨Z2042,Z5415,Z2042,Z2042⟩,⟨Z2677,Z5796,Z2677,Z2677⟩,⟨Z3355,Z6692,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3675,(R Z6863 u68 68),(R u14 Z264 14)⟩,⟨Z1443,Z4678,Z7761,Z1443⟩,⟨(R u12 Z2262 12),Z5550,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u128 (R u88 Z2881 88) 128),(R Z5996 u68 68),(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3864,(R Z7091 u71 71),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1604 u96 96),Z5248,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u45 Z2398 45),Z5647,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3029,Z6276,Z3029,Z3029⟩⟩,⟨⟨Z992,Z4356,(R Z7312 u104 104),Z992⟩,⟨Z1831,Z5358,Z1831,Z1831⟩,⟨Z2575,(R Z5741 u96 96),Z2575,Z2575⟩,⟨(R u128 Z3196 128),Z6544,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z4568,(R Z7582 u28 28),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u109 Z2121 109),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2742,Z5814,Z2742,Z2742⟩,⟨Z3454,(R (R Z6739 u68 68) u71 71),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3462,(R Z6750 u68 68),(R u1 Z6 1)⟩,⟨(R u29 Z1261 29),Z4582,Z7591,(R u29 Z1261 29)⟩,⟨Z2146,(R Z5461 u96 96),Z2146,Z2146⟩,⟨Z2750,(R (R Z5819 u39 39) u103 103),Z2750,Z2750⟩⟩,⟨⟨(R Z321 u8 8),Z3692,(R Z6870 u68 68),(R Z321 u8 8)⟩,⟨(R Z1463 u76 76),Z4684,Z7778,(R Z1463 u76 76)⟩,⟨Z2273,Z5556,Z2273,Z2273⟩,⟨(R u113 Z2921 113),(R Z6006 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3875,(R Z7101 u71 71),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5259 u96 96),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2424 109),(R Z5658 u96 96),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3034,Z6352,Z3034,Z3034⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z4368,Z7327,(R (R Z1011 u24 24) u28 28)⟩,⟨Z1836,(R Z5367 u96 96),Z1836,Z1836⟩,⟨(R u49 Z2586 49),(R Z5746 u96 96),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3229,Z6554,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3510,(R Z6776 u68 68),(R u65 Z29 65)⟩,⟨Z1341,Z4604,Z7628,Z1341⟩,⟨Z2180,(R (R Z5484 u39 39) u103 103),Z2180,Z2180⟩,⟨Z2779,(R (R Z5835 u39 39) u103 103),Z2779,Z2779⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z3756,(R Z6950 u70 70),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1489 93),Z4730,(R Z7810 u104 104),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),Z5572,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2970,(R Z6064 u70 70),Z2970,Z2970⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4202,(R (R Z7146 u71 71) u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,Z5279,Z1737,Z1737⟩,⟨(R u49 Z2493 49),(R (R Z5681 u39 39) u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3054,Z6392,Z3054,Z3054⟩⟩,⟨⟨(R u29 Z1057 29),Z4462,Z7388,(R u29 Z1057 29)⟩,⟨(R u109 Z1905 109),Z5383,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,(R (R Z5765 u39 39) u103 103),Z2626,Z2626⟩,⟨(R u128 Z3301 128),(R Z6604 u104 104),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3593,(R Z6813 u68 68),(R u65 Z69 65)⟩,⟨Z1360,(R (R Z4632 u39 39) u103 103),(R (R Z7709 u28 28) u104 104),Z1360⟩,⟨Z2219,Z5503,Z2219,Z2219⟩,⟨(R Z2813 u39 39),Z5852,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u12 Z519 12),Z3799,(R Z7005 u70 70),(R u12 Z519 12)⟩,⟨(R u29 Z1505 29),Z5212,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),(R Z5603 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2993,(R Z6150 u71 71),Z2993,Z2993⟩⟩,⟨⟨Z927,Z4251,Z7205,Z927⟩,⟨(R Z1786 u39 39),Z5297,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2516 113),(R Z5712 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3087,Z6436,Z3087,Z3087⟩⟩,⟨⟨(R u88 Z1125 88),(R (R (R Z4522 u39 39) u96 96) u103 103),(R Z7517 u28 28),(R u88 Z1125 88)⟩,⟨Z1946,Z5400,Z1946,Z1946⟩,⟨Z2654,Z5783,Z2654,Z2654⟩,⟨Z3326,Z6656,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R Z6843 u68 68),(R u65 Z129 65)⟩,⟨Z1400,Z4653,(R Z7730 u28 28),Z1400⟩,⟨(R u12 Z2246 12),(R (R (R Z5534 u39 39) u96 96) u103 103),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z5962 u68 68),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z562 u76 76),Z3847,(R (R Z7060 u71 71) u104 104),(R Z562 u76 76)⟩,⟨(R u29 Z1565 29),Z5232,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2358 109),(R (R Z5630 u39 39) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3012,Z6216,Z3012,Z3012⟩⟩,⟨⟨Z971,(R Z4325 u96 96),Z7248,Z971⟩,⟨Z1820,Z5330,Z1820,Z1820⟩,⟨(R u113 Z2549 113),(R (R (R Z5730 u39 39) u96 96) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6518 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u88 Z1179 88),(R Z4552 u96 96),(R Z7544 u104 104),(R u88 Z1179 88)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5432 u96 96),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u49 Z2682 49),Z5801,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3375,(R (R Z6717 u68 68) u70 70),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3488,(R Z6755 u68 68),(R u1 Z14 1)⟩,⟨(R u93 Z1287 93),Z4587,Z7601,(R u93 Z1287 93)⟩,⟨Z2156,Z5467,Z2156,Z2156⟩,⟨Z2756,(R (R Z5823 u39 39) u103 103),Z2756,Z2756⟩⟩,⟨⟨Z406,Z3710,(R Z6881 u68 68),Z406⟩,⟨(R u29 Z1469 29),Z4691,Z7789,(R u29 Z1469 29)⟩,⟨Z2280,(R (R Z5560 u39 39) u103 103),Z2280,Z2280⟩,⟨(R u113 Z2939 113),(R Z6014 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z3879,(R (R (R Z7120 u28 28) u71 71) u104 104),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5264 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5662 u96 96),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3041,Z6366,Z3041,Z3041⟩⟩,⟨⟨Z1019,Z4418,(R Z7349 u28 28),Z1019⟩,⟨Z1846,(R Z5371 u96 96),Z1846,Z1846⟩,⟨(R u49 Z2590 49),(R Z5751 u96 96),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R Z3235 u64 64),(R Z6570 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R Z6797 u68 68),(R u65 Z34 65)⟩,⟨Z1346,Z4616,(R Z7692 u28 28),Z1346⟩,⟨Z2185,Z5488,Z2185,Z2185⟩,⟨Z2783,Z5839,Z2783,Z2783⟩⟩,⟨⟨Z505,Z3761,(R Z6955 u70 70),Z505⟩,⟨(R u93 Z1493 93),Z5195,Z7820,(R u93 Z1493 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5578,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2978,(R Z6080 u70 70),Z2978,Z2978⟩⟩,⟨⟨Z883,Z4220,(R Z7154 u71 71),Z883⟩,⟨Z1752,Z5283,Z1752,Z1752⟩,⟨(R u49 Z2502 49),(R (R Z5685 u39 39) u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6408 u28 28),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4483 u39 39) u103 103),Z7491,(R u93 Z1082 93)⟩,⟨Z1924,Z5387,Z1924,Z1924⟩,⟨Z2640,Z5769,Z2640,Z2640⟩,⟨(R u128 Z3311 128),(R Z6612 u104 104),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R (R Z6830 u28 28) u68 68),Z88⟩,⟨(R Z1381 u28 28),(R (R Z4636 u39 39) u103 103),(R Z7714 u28 28),(R Z1381 u28 28)⟩,⟨Z2230,Z5508,Z2230,Z2230⟩,⟨(R Z2834 u103 103),Z5858,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z524,Z3816,(R Z7016 u70 70),Z524⟩,⟨(R u29 Z1509 29),Z5218,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z5614,Z2329,Z2329⟩,⟨Z2997,Z6182,Z2997,Z2997⟩⟩,⟨⟨Z933,(R (R Z4281 u39 39) u103 103),Z7220,Z933⟩,⟨(R Z1791 u39 39),Z5302,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2521 113),(R Z5718 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u128 Z3091 128),Z6444,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u88 Z1136 88),(R Z4527 u96 96),(R Z7523 u104 104),(R u88 Z1136 88)⟩,⟨(R Z1971 u104 104),Z5407,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2663,(R (R Z5789 u39 39) u103 103),Z2663,Z2663⟩,⟨Z3333,Z6668,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3645,(R Z6850 u68 68),(R u12 Z155 12)⟩,⟨Z1407,Z4662,(R Z7741 u104 104),Z1407⟩,⟨(R u12 Z2251 12),(R Z5538 u96 96),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u128 Z2868 128),(R Z5978 u68 68),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u12 Z569 12),Z3855,(R Z7082 u71 71),(R u12 Z569 12)⟩,⟨(R u29 Z1569 29),Z5238,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2381 u78 78),Z5638,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3018,Z6238,Z3018,Z3018⟩⟩,⟨⟨Z982,(R (R Z4338 u39 39) u103 103),Z7272,Z982⟩,⟨Z1824,Z5343,Z1824,Z1824⟩,⟨(R u113 Z2553 113),(R Z5734 u96 96),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3158,(R Z6526 u28 28),Z3158,Z3158⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R (R Z4558 u39 39) u103 103),Z7552,(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2083,(R Z5443 u96 96),Z2083,Z2083⟩,⟨(R u113 Z2719 113),Z5805,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3385,(R (R (R Z6723 u68 68) u70 70) u104 104),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R Z6760 u68 68),(R u65 Z21 65)⟩,⟨Z1307,(R (R Z4591 u39 39) u103 103),(R Z7607 u104 104),Z1307⟩,⟨Z2162,(R (R Z5473 u39 39) u103 103),Z2162,Z2162⟩,⟨Z2769,(R (R Z5827 u39 39) u103 103),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z440 65),Z3719,(R (R (R Z6893 u70 70) u71 71) u104 104),(R u65 Z440 65)⟩,⟨(R u29 Z1476 29),Z4702,(R Z7800 u104 104),(R u29 Z1476 29)⟩,⟨(R Z2291 u76 76),(R (R Z5564 u39 39) u103 103),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2957,(R Z6022 u68 68),Z2957,Z2957⟩⟩,⟨⟨(R Z776 u71 71),Z3883,(R (R Z7129 u71 71) u104 104),(R Z776 u71 71)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5269 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2468 80),Z5669,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3045,Z6374,Z3045,Z3045⟩⟩,⟨⟨(R u88 Z1026 88),Z4436,Z7364,(R u88 Z1026 88)⟩,⟨(R Z1865 u104 104),Z5375,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2604 113),Z5756,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R u128 Z3246 128),Z6578,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R Z6801 u68 68),(R u1 Z38 1)⟩,⟨Z1350,(R (R Z4623 u39 39) u103 103),(R Z7699 u28 28),Z1350⟩,⟨Z2189,Z5493,Z2189,Z2189⟩,⟨Z2787,Z5844,Z2787,Z2787⟩⟩,⟨⟨(R Z509 u76 76),Z3765,(R Z6965 u70 70),(R Z509 u76 76)⟩,⟨(R u93 Z1497 93),Z5201,Z7827,(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z5584,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2985,(R Z6092 u70 70),Z2985,Z2985⟩⟩,⟨⟨Z905,Z4226,(R Z7165 u71 71),Z905⟩,⟨Z1757,(R (R Z5287 u39 39) u103 103),Z1757,Z1757⟩,⟨(R u113 Z2508 113),Z5692,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3079 128),(R Z6420 u104 104),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z1095,Z4506,Z7495,Z1095⟩,⟨Z1931,(R (R Z5391 u39 39) u103 103),Z1931,Z1931⟩,⟨Z2646,Z5774,Z2646,Z2646⟩,⟨(R u128 (R Z3315 u96 96) 128),Z6630,(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,(R (R Z6834 u28 28) u68 68),(R u1 Z92 1)⟩,⟨Z1386,(R (R Z4642 u39 39) u103 103),(R Z7719 u28 28),Z1386⟩,⟨Z2237,Z5520,Z2237,Z2237⟩,⟨(R Z2838 u103 103),Z5863,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z554,Z3825,(R Z7029 u70 70),Z554⟩,⟨(R u93 Z1535 93),Z5222,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5620,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3002,Z6194,Z3002,Z3002⟩⟩,⟨⟨Z953,Z4296,(R Z7239 u28 28),Z953⟩,⟨Z1811,Z5310,Z1811,Z1811⟩,⟨(R u49 Z2525 49),(R Z5722 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u128 Z3095 128),(R (R Z6504 u28 28) u104 104),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z1160,(R Z4532 u96 96),Z7533,Z1160⟩,⟨(R Z1975 u70 70),Z5411,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2674,(R (R Z5793 u39 39) u103 103),Z2674,Z2674⟩,⟨Z3351,Z6682,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3654,(R (R Z6857 u68 68) u104 104),(R u1 Z207 1)⟩,⟨Z1411,Z4670,Z7748,Z1411⟩,⟨(R u12 Z2258 12),(R (R Z5543 u39 39) u103 103),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u128 (R u88 Z2875 88) 128),(R Z5990 u68 68),(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3859,(R (R Z7087 u71 71) u104 104),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1593 93),Z5244,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2386 45),Z5643,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3023,Z6266,Z3023,Z3023⟩⟩,⟨⟨Z986,Z4346,Z7307,Z986⟩,⟨Z1828,(R Z5352 u96 96),Z1828,Z1828⟩,⟨(R u113 Z2557 113),(R Z5738 u96 96),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3182 u64 64),(R Z6538 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z4563,(R Z7579 u28 28),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u109 Z2110 109),Z5452,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2736,Z5810,Z2736,Z2736⟩,⟨Z3437,(R (R Z6735 u68 68) u71 71),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R (R Z6771 u68 68) u104 104),(R u65 Z25 65)⟩,⟨(R Z1329 u28 28),Z4597,Z7614,(R Z1329 u28 28)⟩,⟨Z2176,Z5480,Z2176,Z2176⟩,⟨Z2775,(R (R Z5831 u39 39) u103 103),Z2775,Z2775⟩⟩,⟨⟨Z459,Z3733,(R Z6925 u70 70),Z459⟩,⟨(R u93 Z1485 93),Z4716,(R Z7805 u104 104),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),Z5568,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2964,(R Z6046 u70 70),Z2964,Z2964⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3963,(R Z7139 u71 71),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,Z5275,Z1733,Z1733⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5676,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3049,Z6384,Z3049,Z3049⟩⟩,⟨⟨(R Z1039 u68 68),Z4445,(R Z7374 u104 104),(R Z1039 u68 68)⟩,⟨(R (R Z1869 u68 68) u104 104),Z5379,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2614 113),(R (R Z5761 u39 39) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R u128 Z3293 128),Z6588,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R Z6809 u68 68),(R u1 Z42 1)⟩,⟨Z1356,(R (R Z4627 u39 39) u103 103),(R (R Z7705 u28 28) u104 104),Z1356⟩,⟨Z2209,Z5498,Z2209,Z2209⟩,⟨Z2796,Z5848,Z2796,Z2796⟩⟩,⟨⟨(R u12 Z513 12),Z3793,(R (R Z6987 u28 28) u70 70),(R u12 Z513 12)⟩,⟨(R u29 Z1501 29),Z5206,Z7838,(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z5593,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2989,(R (R Z6126 u28 28) u71 71),Z2989,Z2989⟩⟩,⟨⟨Z920,Z4240,(R Z7180 u104 104),Z920⟩,⟨Z1762,(R (R Z5291 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2512 113),Z5706,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 Z3083 128),Z6428,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4518 u96 96),(R Z7513 u28 28),(R Z1116 u24 24)⟩,⟨Z1940,(R (R Z5395 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2650,Z5778,Z2650,Z2650⟩,⟨Z3319,Z6638,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,(R Z6839 u68 68),(R u1 Z102 1)⟩,⟨Z1392,(R (R Z4647 u39 39) u103 103),(R Z7724 u28 28),Z1392⟩,⟨Z2241,Z5526,Z2241,Z2241⟩,⟨Z2843,(R (R Z5954 u68 68) u70 70),Z2843,Z2843⟩⟩,⟨⟨Z558,Z3830,(R Z7046 u71 71),Z558⟩,⟨(R u29 Z1555 29),Z5228,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5626 u39 39) u103 103),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3006,Z6206,Z3006,Z3006⟩⟩,⟨⟨Z960,Z4308,(R Z7243 u28 28),Z960⟩,⟨Z1815,(R Z5316 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2529 49),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3102,(R Z6512 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R Z1170 u24 24),(R Z4547 u96 96),(R Z7540 u104 104),(R Z1170 u24 24)⟩,⟨Z2044,Z5416,Z2044,Z2044⟩,⟨Z2678,Z5797,Z2678,Z2678⟩,⟨Z3357,Z6694,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u14 Z265 14),Z3677,(R Z6864 u68 68),(R u14 Z265 14)⟩,⟨Z1448,Z4679,(R Z7769 u104 104),Z1448⟩,⟨Z2263,(R (R Z5551 u39 39) u103 103),Z2263,Z2263⟩,⟨(R u128 (R u88 Z2884 88) 128),(R (R Z5998 u68 68) u104 104),(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3866,(R Z7092 u71 71),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5249,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u109 Z2409 109),Z5652,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3030,Z6278,Z3030,Z3030⟩⟩,⟨⟨Z993,Z4358,Z7314,Z993⟩,⟨Z1832,(R Z5363 u96 96),Z1832,Z1832⟩,⟨(R u49 Z2576 49),(R Z5742 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u128 Z3198 128),Z6546,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R u88 Z1249 88) u96 96),Z4574,(R Z7583 u28 28),(R (R u88 Z1249 88) u96 96)⟩,⟨(R u109 Z2122 109),(R Z5457 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2743,Z5815,Z2743,Z2743⟩,⟨Z3455,(R (R (R Z6740 u68 68) u71 71) u104 104),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3463,(R Z6751 u68 68),(R u1 Z8 1)⟩,⟨Z1278,Z4583,Z7594,Z1278⟩,⟨Z2150,(R Z5462 u96 96),Z2150,Z2150⟩,⟨Z2751,(R (R Z5820 u39 39) u103 103),Z2751,Z2751⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3694,(R Z6871 u68 68),(R (R Z322 u8 8) u39 39)⟩,⟨(R (R Z1464 u76 76) u96 96),Z4686,Z7782,(R (R Z1464 u76 76) u96 96)⟩,⟨Z2274,Z5557,Z2274,Z2274⟩,⟨(R u113 Z2927 113),(R Z6008 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3876,(R Z7103 u71 71),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R Z5260 u39 39) u96 96) u103 103),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2435,(R Z5659 u96 96),Z2435,Z2435⟩,⟨Z3035,(R Z6358 u28 28),Z3035,Z3035⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z4380 u96 96),(R (R Z7345 u28 28) u104 104),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1837,(R Z5368 u96 96),Z1837,Z1837⟩,⟨(R u49 Z2587 49),(R Z5747 u96 96),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3232 u64 64),Z6556,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3512,(R Z6793 u68 68),(R u65 Z30 65)⟩,⟨Z1342,Z4608,Z7630,Z1342⟩,⟨Z2182,(R (R Z5485 u39 39) u103 103),Z2182,Z2182⟩,⟨Z2780,(R (R Z5836 u39 39) u103 103),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z475 12),Z3758,(R (R Z6951 u70 70) u104 104),(R u12 Z475 12)⟩,⟨(R u93 Z1490 93),Z4731,(R Z7815 u104 104),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),Z5573,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2971,(R (R Z6072 u70 70) u104 104),Z2971,Z2971⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4206,(R (R Z7147 u71 71) u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,Z5280,Z1749,Z1749⟩,⟨(R u49 Z2494 49),(R (R Z5682 u39 39) u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3055,Z6394,Z3055,Z3055⟩⟩,⟨⟨(R u93 Z1070 93),Z4466,Z7389,(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),Z5384,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,(R (R Z5766 u39 39) u103 103),Z2628,Z2628⟩,⟨(R u128 Z3302 128),(R Z6606 u104 104),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3594,(R Z6814 u68 68),(R u65 Z70 65)⟩,⟨Z1375,(R (R Z4633 u39 39) u103 103),(R (R Z7710 u28 28) u104 104),Z1375⟩,⟨Z2223,Z5504,Z2223,Z2223⟩,⟨Z2818,Z5853,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z520 12),Z3800,(R (R Z7009 u70 70) u104 104),(R u12 Z520 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5213,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2325 109),(R Z5604 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2994,(R Z6156 u71 71),Z2994,Z2994⟩⟩,⟨⟨Z930,Z4276,(R Z7207 u104 104),Z930⟩,⟨(R Z1787 u39 39),Z5299,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2517 113),(R Z5714 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3088,Z6438,Z3088,Z3088⟩⟩,⟨⟨Z1128,(R (R (R Z4523 u39 39) u96 96) u103 103),(R Z7518 u28 28),Z1128⟩,⟨Z1948,Z5401,Z1948,Z1948⟩,⟨Z2659,Z5784,Z2659,Z2659⟩,⟨Z3327,Z6658,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R Z6845 u68 68),(R u65 Z130 65)⟩,⟨Z1403,Z4656,(R Z7733 u104 104),Z1403⟩,⟨Z2248,(R Z5535 u96 96),Z2248,Z2248⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z5966 u68 68),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z563 u76 76),Z3848,(R Z7061 u71 71),(R Z563 u76 76)⟩,⟨(R u29 Z1566 29),Z5233,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2360 109),(R (R Z5631 u39 39) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3015,Z6218,Z3015,Z3015⟩⟩,⟨⟨Z979,(R Z4326 u96 96),(R Z7249 u104 104),Z979⟩,⟨Z1821,(R (R Z5332 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R (R (R Z5731 u39 39) u96 96) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6520 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u88 Z1181 88),Z4553,Z7546,(R u88 Z1181 88)⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R Z5435 u39 39) u103 103),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u113 Z2708 113),Z5802,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3378,(R (R Z6718 u68 68) u70 70),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R (R Z6756 u68 68) u104 104),(R u1 Z18 1)⟩,⟨(R u93 Z1293 93),Z4588,Z7602,(R u93 Z1293 93)⟩,⟨Z2157,Z5469,Z2157,Z2157⟩,⟨Z2757,(R (R Z5824 u39 39) u103 103),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z408 1),Z3715,(R (R Z6887 u70 70) u71 71),(R u1 Z408 1)⟩,⟨(R u29 Z1472 29),Z4694,(R Z7797 u104 104),(R u29 Z1472 29)⟩,⟨Z2282,(R (R Z5561 u39 39) u103 103),Z2282,Z2282⟩,⟨Z2942,(R Z6016 u68 68),Z2942,Z2942⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z3880,(R (R Z7121 u28 28) u71 71),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5265 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5664 u39 39) u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3042,Z6368,Z3042,Z3042⟩⟩,⟨⟨(R u88 Z1020 88),Z4420,Z7355,(R u88 Z1020 88)⟩,⟨Z1847,(R Z5372 u96 96),Z1847,Z1847⟩,⟨(R u49 Z2591 49),(R Z5752 u96 96),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R u128 Z3242 128),(R Z6572 u104 104),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨Z35,Z3540,(R (R Z6798 u68 68) u104 104),Z35⟩,⟨Z1347,Z4618,(R Z7693 u28 28),Z1347⟩,⟨Z2186,Z5489,Z2186,Z2186⟩,⟨Z2784,Z5840,Z2784,Z2784⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3762,(R (R Z6960 u28 28) u70 70),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1494 93),(R Z5197 u96 96),Z7823,(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z5579,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2979,(R Z6082 u70 70),Z2979,Z2979⟩⟩,⟨⟨Z894,(R (R Z4222 u39 39) u103 103),(R Z7156 u71 71),Z894⟩,⟨Z1753,Z5284,Z1753,Z1753⟩,⟨(R u49 Z2505 49),(R (R Z5686 u39 39) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6412,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u93 Z1083 93),Z4490,Z7492,(R u93 Z1083 93)⟩,⟨Z1925,Z5388,Z1925,Z1925⟩,⟨Z2642,Z5770,Z2642,Z2642⟩,⟨(R u128 (R Z3312 u96 96) 128),(R Z6616 u104 104),(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R (R (R Z6831 u28 28) u68 68) u104 104),(R u1 Z89 1)⟩,⟨(R Z1383 u28 28),(R (R Z4638 u39 39) u103 103),(R Z7715 u28 28),(R Z1383 u28 28)⟩,⟨Z2233,(R Z5510 u96 96),Z2233,Z2233⟩,⟨Z2835,Z5859,Z2835,Z2835⟩⟩,⟨⟨Z531,Z3818,(R Z7017 u70 70),Z531⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5219,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2330 45),(R (R Z5617 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2998,(R Z6190 u28 28),Z2998,Z2998⟩⟩,⟨⟨Z934,(R (R Z4282 u39 39) u103 103),Z7221,Z934⟩,⟨Z1799,Z5307,Z1799,Z1799⟩,⟨Z2522,(R Z5719 u96 96),Z2522,Z2522⟩,⟨Z3092,(R Z6494 u28 28),Z3092,Z3092⟩⟩,⟨⟨Z1139,(R Z4528 u96 96),Z7528,Z1139⟩,⟨(R (R Z1972 u70 70) u104 104),Z5408,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2668,(R (R Z5790 u39 39) u103 103),Z2668,Z2668⟩,⟨Z3335,Z6674,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3647,(R Z6852 u68 68),(R u12 Z161 12)⟩,⟨Z1408,Z4664,(R Z7742 u104 104),Z1408⟩,⟨(R u12 Z2252 12),(R Z5539 u96 96),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u88 Z2870 88),(R Z5980 u68 68),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u12 Z574 12),Z3856,(R (R Z7084 u28 28) u71 71),(R u12 Z574 12)⟩,⟨(R u93 Z1590 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2382,Z5639,Z2382,Z2382⟩,⟨Z3019,(R Z6250 u28 28),Z3019,Z3019⟩⟩,⟨⟨Z983,(R (R Z4340 u39 39) u103 103),Z7278,Z983⟩,⟨Z1825,Z5347,Z1825,Z1825⟩,⟨(R u113 Z2554 113),(R Z5735 u96 96),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3176,(R Z6528 u28 28),Z3176,Z3176⟩⟩,⟨⟨(R u88 Z1231 88),(R (R Z4559 u39 39) u103 103),Z7553,(R u88 Z1231 88)⟩,⟨(R u45 Z2084 45),(R (R Z5446 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2720 113),Z5806,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3433,(R (R Z6724 u68 68) u70 70),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R Z6762 u68 68),(R u65 Z22 65)⟩,⟨Z1316,(R (R Z4592 u39 39) u103 103),(R Z7608 u104 104),Z1316⟩,⟨Z2164,Z5474,Z2164,Z2164⟩,⟨Z2770,(R (R Z5828 u39 39) u103 103),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z441 65),Z3722,(R (R Z6895 u70 70) u71 71),(R u65 Z441 65)⟩,⟨(R u29 Z1477 29),Z4706,(R Z7801 u104 104),(R u29 Z1477 29)⟩,⟨(R Z2292 u76 76),(R (R Z5565 u39 39) u103 103),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2958,(R Z6024 u68 68),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z3884,(R Z7131 u71 71),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5270,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z5672 u39 39) u103 103),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3046,Z6378,Z3046,Z3046⟩⟩,⟨⟨(R u88 Z1028 88),(R (R Z4438 u39 39) u103 103),(R Z7370 u104 104),(R u88 Z1028 88)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5376,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2605 113),Z5757,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3263,Z6580,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R Z6802 u68 68),(R u1 Z39 1)⟩,⟨Z1353,(R (R Z4624 u39 39) u103 103),(R Z7700 u28 28),Z1353⟩,⟨Z2197,Z5495,Z2197,Z2197⟩,⟨Z2789,Z5845,Z2789,Z2789⟩⟩,⟨⟨(R Z510 u78 78),Z3767,(R (R Z6982 u28 28) u70 70),(R Z510 u78 78)⟩,⟨(R u93 Z1498 93),Z5202,Z7828,(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),Z5585,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2986,(R Z6102 u71 71),Z2986,Z2986⟩⟩,⟨⟨Z906,Z4228,(R Z7168 u71 71),Z906⟩,⟨Z1759,(R (R Z5288 u39 39) u103 103),Z1759,Z1759⟩,⟨(R u113 Z2509 113),Z5694,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3080,Z6422,Z3080,Z3080⟩⟩,⟨⟨Z1101,Z4510,Z7496,Z1101⟩,⟨Z1934,(R (R Z5392 u39 39) u103 103),Z1934,Z1934⟩,⟨Z2647,Z5775,Z2647,Z2647⟩,⟨(R u128 (R Z3316 u96 96) 128),Z6632,(R u128 (R Z3316 u96 96) 128),(R u128 (R Z3316 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3618,(R (R Z6835 u28 28) u68 68),(R u1 Z99 1)⟩,⟨Z1388,(R (R Z4643 u39 39) u103 103),(R Z7720 u28 28),Z1388⟩,⟨Z2238,(R Z5521 u96 96),Z2238,Z2238⟩,⟨(R Z2839 u103 103),Z5864,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z555,Z3826,(R Z7039 u71 71),Z555⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5224 u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u45 Z2335 45),Z5622,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3003,Z6198,Z3003,Z3003⟩⟩,⟨⟨Z954,Z4300,(R (R Z7240 u28 28) u104 104),Z954⟩,⟨(R Z1812 u103 103),Z5311,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2526 49),(R Z5723 u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u128 Z3096 128),(R Z6506 u28 28),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z1161,(R Z4539 u96 96),Z7535,Z1161⟩,⟨(R (R Z1976 u70 70) u104 104),Z5412,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2675,(R (R Z5794 u39 39) u103 103),Z2675,Z2675⟩,⟨Z3352,Z6684,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3668,(R (R Z6859 u68 68) u104 104),(R (R Z244 u70 70) u71 71)⟩,⟨Z1412,Z4672,Z7749,Z1412⟩,⟨(R u12 Z2260 12),Z5545,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u128 Z2877 128),(R Z5992 u68 68),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3860,(R Z7088 u71 71),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1594 93),Z5245,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2394 45),Z5644,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3026,Z6270,Z3026,Z3026⟩⟩,⟨⟨Z988,Z4350,(R Z7309 u28 28),Z988⟩,⟨Z1829,Z5353,Z1829,Z1829⟩,⟨(R u113 Z2558 113),(R Z5739 u96 96),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3183,(R Z6540 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u88 Z1240 88),Z4565,(R (R Z7580 u28 28) u104 104),(R u88 Z1240 88)⟩,⟨(R u109 Z2115 109),Z5453,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2737,Z5811,Z2737,Z2737⟩,⟨Z3451,(R (R (R Z6737 u28 28) u68 68) u71 71),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,(R Z6772 u68 68),(R u65 Z26 65)⟩,⟨(R Z1330 u28 28),Z4598,Z7618,(R Z1330 u28 28)⟩,⟨Z2177,(R (R Z5481 u39 39) u103 103),Z2177,Z2177⟩,⟨Z2776,(R (R Z5832 u39 39) u103 103),Z2776,Z2776⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3735,(R Z6946 u70 70),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1486 93),Z4718,(R Z7806 u104 104),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),Z5569,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2965,(R Z6052 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4194,(R Z7141 u71 71),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,Z5276,Z1734,Z1734⟩,⟨(R u128 (R u80 Z2480 80) 128),Z5677,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3050,Z6386,Z3050,Z3050⟩⟩,⟨⟨Z1042,Z4446,Z7377,Z1042⟩,⟨(R (R Z1870 u68 68) u104 104),Z5380,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2615 113),(R (R Z5762 u39 39) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R u128 Z3295 128),Z6592,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R (R Z6810 u68 68) u104 104),(R u1 Z43 1)⟩,⟨Z1357,(R (R Z4628 u39 39) u103 103),(R (R Z7706 u28 28) u104 104),Z1357⟩,⟨Z2211,Z5500,Z2211,Z2211⟩,⟨Z2802,Z5849,Z2802,Z2802⟩⟩,⟨⟨(R u12 Z516 12),Z3794,(R Z6994 u70 70),(R u12 Z516 12)⟩,⟨(R u29 Z1502 29),Z5207,Z7844,(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),Z5594,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2990,(R (R Z6128 u28 28) u71 71),Z2990,Z2990⟩⟩,⟨⟨Z923,Z4242,Z7183,Z923⟩,⟨Z1763,Z5294,Z1763,Z1763⟩,⟨(R u113 Z2513 113),Z5707,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 Z3084 128),Z6430,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4519 u96 96),(R (R Z7514 u28 28) u104 104),(R Z1117 u24 24)⟩,⟨Z1941,(R (R Z5396 u39 39) u103 103),Z1941,Z1941⟩,⟨Z2651,Z5779,Z2651,Z2651⟩,⟨Z3320,Z6640,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,(R (R Z6840 u68 68) u104 104),(R u1 Z103 1)⟩,⟨Z1394,(R (R Z4648 u39 39) u103 103),(R Z7725 u28 28),Z1394⟩,⟨Z2242,Z5527,Z2242,Z2242⟩,⟨Z2846,(R (R Z5956 u68 68) u70 70),Z2846,Z2846⟩⟩,⟨⟨(R Z559 u76 76),Z3842,(R Z7047 u71 71),(R Z559 u76 76)⟩,⟨(R u29 Z1556 29),Z5229,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5627 u39 39) u103 103),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3008,Z6210,Z3008,Z3008⟩⟩,⟨⟨Z962,Z4310,(R Z7244 u28 28),Z962⟩,⟨(R Z1817 u103 103),Z5322,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),(R (R (R Z5727 u39 39) u96 96) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3105,(R Z6514 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R Z1172 u24 24),(R Z4548 u96 96),(R Z7541 u104 104),(R Z1172 u24 24)⟩,⟨Z2047,(R Z5420 u96 96),Z2047,Z2047⟩,⟨Z2679,Z5798,Z2679,Z2679⟩,⟨Z3359,Z6696,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3689,(R Z6865 u68 68),(R u14 Z267 14)⟩,⟨Z1454,Z4680,(R Z7770 u104 104),Z1454⟩,⟨Z2269,Z5552,Z2269,Z2269⟩,⟨Z2893,(R (R Z6000 u68 68) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3868,(R Z7097 u71 71),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5253,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2411 109),(R Z5654 u96 96),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3031,Z6282,Z3031,Z3031⟩⟩,⟨⟨Z999,Z4362,Z7315,Z999⟩,⟨Z1833,(R Z5364 u96 96),Z1833,Z1833⟩,⟨(R u49 Z2577 49),(R Z5743 u96 96),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3209,Z6548,Z3209,Z3209⟩⟩,⟨⟨Z1254,Z4576,(R Z7584 u28 28),Z1254⟩,⟨(R u109 Z2128 109),(R Z5458 u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2747,Z5816,Z2747,Z2747⟩,⟨Z3456,(R (R Z6741 u68 68) u71 71),Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36053 ok36053)
