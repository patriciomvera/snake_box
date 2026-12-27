import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s41712 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 1062968270456193062) (lf 57349)) (node (lf 1315106069726666756) (lf 9371864807339775852568) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 869299194305118384) (lf 131954281152576) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274535) (lf 7305577262904345001996) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205143287027277828) (lf 3539291) (lf 118760410185796) (lf 9740205143287027277828)) (node (lf 91277957943850287122169894) (lf 117658348077086) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560262138234951729288) (lf 738675560569667598) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906480301) (lf 14496677902) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 7526983229984559317008) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 95669054717996) (lf 33538930286629) (lf 33538930286629)) (node (lf 1080987069898653840) (lf 118758397141030) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16577880275) (lf 8707908119275567382548) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 6420178589958019465240) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526453) (lf 7896125293534955274286) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 101164197019656) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186097745982) (lf 127555697705016) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4630585349) (lf 3277107) (lf 7674737344151785357360) (lf 4630585349)) (node (lf 100067236438150) (lf 117658348077086) (lf 100067236438150) (lf 100067236438150)) (node (lf 1026932878649892996) (lf 139651667968076) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266164902) (lf 127552744914956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 3342697) (lf 1071965571556163654) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 100067235512366) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12248998395249496195084) (lf 882790749048438804) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9372026984762366017710) (lf 6789077440436839301140) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 114908697059469) (lf 6641602564839673528336) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702859460773) (lf 8855256905078282829868) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856248672326) (lf 1071957876786708536) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 65427854778423) (lf 9076590800270807924758) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 7895918115861830975622) (lf 1245208) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564843) (lf 7379562419573154644020) (lf 1564843) (lf 1564843)) (node (lf 193520556818512) (lf 7674638242969750470664) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195139) (lf 129755660517446) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 9076843016143592292400) (lf 13221798021)) (node (lf 59926672416805) (lf 7527055295275178770462) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259987013) (lf 747682759421771784) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 7305703363693911605260) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743109) (lf 3219847) (lf 1071984269159415912) (lf 95117487743109)) (node (lf 97318524526737) (lf 109963377180726) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854109071898132676) (lf 1071941933532561430) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 70926084186217) (lf 135249863294996) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10134659219) (lf 9371729694952907980816) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 9371864818334892130348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 118761215713360) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805189939383) (lf 101166076067876) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 101715094462601) (lf 7379481339386699038744) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058221) (lf 139650057355316) (lf 12685058221) (lf 12685058221)) (node (lf 1594336947366314084) (lf 882780302345797640) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3326217) (lf 1769600) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3457357) (lf 1071975470918910008) (lf 13355786375)) (node (lf 130303739076749) (lf 7896026205547059920926) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906183) (lf 747682759690207244) (lf 128107668906183) (lf 128107668906183)) (node (lf 13429734148748914294828) (lf 8781587004781436207116) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 25840603750407) (lf 6420151563962208682000) (lf 25840603750407) (lf 25840603750407)) (node (lf 3691421747) (lf 139651399532616) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192721) (lf 1048699) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074417) (lf 7674728321559367811092) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 810731505810817156) (lf 9371810759746200797200) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651826838) (lf 7527091332868290822190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 81372987424776) (lf 680011) (lf 680011)) (node (lf 135255501242552) (lf 130853024677926) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 19059408916) (lf 7527091320773662916632) (lf 19059408916) (lf 19059408916)) (node (lf 12953575583) (lf 117659958689846) (lf 12953575583) (lf 12953575583)) (node (lf 7852564517) (lf 118756383653896) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 8560172045895129923620) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1161938600137375748) (lf 3260711) (lf 7305739412282139934768) (lf 1161938600137375748)) (node (lf 125905692565637) (lf 139648178307096) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115624272048) (lf 9371954901322555981888) (lf 106115624272048) (lf 106115624272048)) (node (lf 7986798631) (lf 666609719254876172) (lf 7986798631) (lf 7986798631))) (node (node (lf 84122371432581) (lf 3440993) (lf 1071964472044535876) (lf 84122371432581)) (node (lf 131403519221931) (lf 9371909846634584522782) (lf 131403519221931) (lf 131403519221931)) (node (lf 5167996939) (lf 891797947900542990) (lf 5167996939) (lf 5167996939)) (node (lf 69826572574767) (lf 9530507278) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 26939175854089) (lf 94567664025616) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987297813) (lf 6715425585324827770924) (lf 64324987297813) (lf 64324987297813)) (node (lf 679955) (lf 1107976778201088038) (lf 679955) (lf 679955)) (node (lf 1675403390463279156) (lf 101165136543766) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118207768879251) (lf 7526983234382605828120) (lf 118207768879251) (lf 118207768879251)) (node (lf 516157) (lf 131953073193006) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 14496628744) (lf 8523604055) (lf 8523604055)) (node (lf 140204243271870) (lf 12349079608) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 972891880533131312) (lf 2483200005)) (node (lf 1035927981531652230) (lf 6641602572536254922782) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1468220762355195910) (lf 131955757547606) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 13282160193960349040712) (lf 9396289548) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7453250302387237781643) (lf 3244399) (lf 1098997070293794896) (lf 7453250302387237781643)) (node (lf 26941189365777) (lf 1425454) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306155323595) (lf 1044920335634071572) (lf 130306155323595) (lf 130306155323595)) (node (lf 1144045712696983726) (lf 8559964871516177481748) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 97316510998665) (lf 7527046280379342618640) (lf 97316510998665) (lf 97316510998665)) (node (lf 9002857885867424759972) (lf 105564659515436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415315) (lf 1044942876092203076) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 7674728322658879438870) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026205551422750854) (lf 6420241640352802766872) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1400987) (lf 8855301945472603127860) (lf 1400987) (lf 1400987)) (node (lf 123710025179345) (lf 7231952413996934955016) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293443) (lf 14497218640) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 1071953476928258096) (lf 1543577607)) (node (lf 90671650296583557193433100) (lf 9371729702649489375262) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259986953) (lf 936833943771676680) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 7231952416195958210572) (lf 16040943787) (lf 16040943787))) (node (node (lf 774698310208405636) (lf 3408255) (lf 129756868640876) (lf 774698310208405636)) (node (lf 132503030849681) (lf 131953610063926) (lf 132503030849681) (lf 132503030849681)) (node (lf 8707854107422429315212) (lf 11812429872) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 70926084186161) (lf 7674638249566820237332) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14161207443) (lf 98965710602256) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 8855401020266358947884) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272279) (lf 114359612211280) (lf 15101272279) (lf 15101272279)) (node (lf 16577896633) (lf 14496858148) (lf 16577896633) (lf 16577896633))) (node (node (lf 119307280490633) (lf 8855220865286147522584) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592311) (lf 7527136373262611120182) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 9076689871766028861448) (lf 1925351) (lf 1925351)) (node (lf 3162383) (lf 15570305128) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208417415) (lf 3244369) (lf 8560181070686570725444) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 105563719991326) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035269) (lf 891797947766325260) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726093) (lf 1062968268711362572) (lf 15906726093) (lf 15906726093))) (node (node (lf 96216999387275) (lf 7379382255796850196496) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282405043) (lf 139651667968076) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579145) (lf 882795697320525860) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 9076680871163843870740) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 98966046916740) (lf 9371846788543219826704) (lf 98966046916740) (lf 98966046916740)) (node (lf 31339772813337) (lf 9371765740242601426990) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810635) (lf 7305577260705321746440) (lf 1810635) (lf 1810635)) (node (lf 16443613405) (lf 108863462883376) (lf 16443613405) (lf 16443613405))) (node (node (lf 1288081172555022350) (lf 9371765728147973521432) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 17114325175) (lf 9371909859828724056118) (lf 17114325175) (lf 17114325175)) (node (lf 15638241477) (lf 1044909888931430408) (lf 15638241477) (lf 15638241477)) (node (lf 3522845) (lf 1062968270321975332) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 9076626843361478115376) (lf 1138823)) (node (lf 125356406513796) (lf 94568603549726) (lf 125356406513796) (lf 125356406513796)) (node (lf 6778626117) (lf 8855355999663247949896) (lf 6778626117) (lf 6778626117)) (node (lf 15638257863) (lf 90169349013516) (lf 15638257863) (lf 15638257863))) (node (node (lf 684626317392527492) (lf 3539297) (lf 936857582734803014) (lf 684626317392527492)) (node (lf 131403519221903) (lf 105564659515436) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 1071941932995690510) (lf 1679437) (lf 1679437)) (node (lf 140203907735787) (lf 9002749776382260445198) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44531361882121) (lf 105562780467216) (lf 44531361882121) (lf 44531361882121)) (node (lf 99517816152213) (lf 98967589650476) (lf 99517816152213) (lf 99517816152213)) (node (lf 133055269986450) (lf 936845489918836784) (lf 133055269986450) (lf 133055269986450)) (node (lf 2007269) (lf 14496743446) (lf 2007269) (lf 2007269))) (node (node (lf 100615582834823) (lf 9371657641756916432920) (lf 100615582834823) (lf 100615582834823)) (node (lf 1007679) (lf 9371954891426951331886) (lf 1007679) (lf 1007679)) (node (lf 17114603743) (lf 134149546344456) (lf 17114603743) (lf 17114603743)) (node (lf 70927023743073) (lf 127556503011396) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 936845488106897456) (lf 10000343173)) (node (lf 15772000427) (lf 94568603549726) (lf 15772000427) (lf 15772000427)) (node (lf 127008023044231) (lf 96767426125872) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175145191) (lf 8560027917512914272268) (lf 16175145191) (lf 16175145191))) (node (node (lf 5167521805) (lf 3457393) (lf 9076843033735778336848) (lf 5167521805)) (node (lf 62125695688721) (lf 100067638165556) (lf 62125695688721) (lf 62125695688721)) (node (lf 130305886871693) (lf 738675561106538518) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946257) (lf 101165002326036) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 792713258540826760) (lf 6641611572038928285712) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9002857885867424645268) (lf 7527172396562072010796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 107762542444612) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783927) (lf 972891878788300822) (lf 17114783927) (lf 17114783927))) (node (node (lf 31337759301641) (lf 7527046284777389129752) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575917) (lf 9371846808334429126708) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095064) (lf 8560117987306438590472) (lf 123709958095064) (lf 123709958095064)) (node (lf 3482023) (lf 134154378182736) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 8560172056890246201400) (lf 2617368583)) (node (lf 97318390292645) (lf 98966650126366) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874249) (lf 1098963530357309448) (lf 57729796874249) (lf 57729796874249)) (node (lf 59930564993069) (lf 8560172032700990390284) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 918828891447050372) (lf 3539327) (lf 134154915151988) (lf 918828891447050372)) (node (lf 132504104607889) (lf 1572928) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843418185) (lf 13959913552) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 792714906867990548) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 172051) (lf 7379517363785671557136) (lf 172051) (lf 172051)) (node (lf 100617327796375) (lf 7084360467899201519662) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384921) (lf 14496563323) (lf 14564384921) (lf 14564384921)) (node (lf 16443580633) (lf 134151425392676) (lf 16443580633) (lf 16443580633))) (node (node (lf 972878684850667668) (lf 7379508360984463310872) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228309039) (lf 9371810780636921724982) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 9002947931467330224136) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 135255903092846) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3359063) (lf 972891881875308612) (lf 1122313)) (node (lf 26941189349415) (lf 7527172388865490616350) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595131529) (lf 1044912087619141644) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823949) (lf 6051198666989325418510) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96217938911371) (lf 8855121781696298680336) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 2080894) (lf 16308953267) (lf 16308953267)) (node (lf 132505178579089) (lf 1062939680268189732) (lf 132505178579089) (lf 132505178579089)) (node (lf 8892402629997261095088) (lf 8560226080294565445652) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 47830433718291) (lf 9371864802941729341456) (lf 47830433718291) (lf 47830433718291)) (node (lf 1405158271937314840) (lf 7896071250339426730030) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1826971) (lf 8781316786604770230280) (lf 1826971) (lf 1826971)) (node (lf 16376496316) (lf 129754184122416) (lf 16376496316) (lf 16376496316))) (node (node (lf 855771350710796430) (lf 7896071238244798824472) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9371810785588483047582) (lf 7896107289032050409536) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906676901) (lf 7305550241306580729868) (lf 15906676901) (lf 15906676901)) (node (lf 3473695) (lf 6789194543922755797030) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1089541) (lf 3457327) (lf 8560172052492199690288) (lf 1089541)) (node (lf 1324114368627269638) (lf 105563719991326) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 125907840344261) (lf 131954818023496) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 107761535320076) (lf 16040911015) (lf 16040911015))) (node (node (lf 900803498022609030) (lf 3178857) (lf 1098997069622706246) (lf 900803498022609030)) (node (lf 7010555477762724118670) (lf 117659287601196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162629) (lf 9933119508) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735727) (lf 1062968268845580302) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10035389090457605750792) (lf 117657408552976) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101716973625493) (lf 7084369473998944649260) (lf 101716973625493) (lf 101716973625493)) (node (lf 186924762021908) (lf 1107982275759226928) (lf 186924762021908) (lf 186924762021908)) (node (lf 2023543) (lf 135249997512726) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532435) (lf 100065759117336) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 100067638165556) (lf 1548467) (lf 1548467)) (node (lf 17114587295) (lf 972868788104249352) (lf 17114587295) (lf 17114587295)) (node (lf 1729453183866896480) (lf 13154385988) (lf 1729453183866896480) (lf 1729453183866896480)))) (node (node (node (lf 11074117765) (lf 3522875) (lf 1098997068146311216) (lf 11074117765)) (node (lf 1417261) (lf 6641611579735509680158) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789254) (lf 698139315229851656) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638241481) (lf 7305658327697637818380) (lf 15638241481) (lf 15638241481))) (node (node (lf 5167751181) (lf 3228023) (lf 1071971069114302544) (lf 5167751181)) (node (lf 62126769446929) (lf 1474612) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306155323533) (lf 891797948437413910) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913457) (lf 14496727060) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 936845489248256136) (lf 7527055287578597376016) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 65424767508519) (lf 112161729380396) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068487) (lf 1071965573368102982) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421719) (lf 1071975468637208598) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1261038683667218440) (lf 9371720692151699734552) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 499757) (lf 9371864822732938641460) (lf 499757) (lf 499757)) (node (lf 843877) (lf 8560172030501967134728) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 15839461484) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 972886383511781432) (lf 4765048839)) (node (lf 97318390243469) (lf 7084369466302363254814) (lf 97318390243469) (lf 97318390243469)) (node (lf 110514274869385) (lf 698140415009931276) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429734148749317144652) (lf 8560181039900245147660) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 25839664226315) (lf 3342721) (lf 1071986462277091436) (lf 25839664226315)) (node (lf 8855301943827497320592) (lf 1638472) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843418129) (lf 15973179502) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107241) (lf 972878684514353172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 172037) (lf 9371765723749927010320) (lf 172037) (lf 172037)) (node (lf 7010591510958326464662) (lf 8855247898978539700270) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564270233) (lf 5460866824533992112136) (lf 14564270233) (lf 14564270233)) (node (lf 135256306680024) (lf 107763280150566) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1302683) (lf 8264952076524132401176) (lf 1302683) (lf 1302683)) (node (lf 8523341871) (lf 112162400469046) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 1062968268442927112) (lf 7047258149) (lf 7047258149)) (node (lf 3375385) (lf 16509829238) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79791760533807327459983364) (lf 3539287) (lf 1044953873959944260) (lf 79791760533807327459983364)) (node (lf 61026184060943) (lf 112160789856286) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906121) (lf 85221547442188) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057627309) (lf 91268994875406) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 783705509597364358) (lf 6420178585559972954128) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638579237) (lf 6641611587432091074604) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353681) (lf 792724804284579878) (lf 132506252353681) (lf 132506252353681)) (node (lf 111830139851395719213236274) (lf 1062968269248233492) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 47832447000599) (lf 139647641436176) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719513) (lf 109962840309806) (lf 106115288719513) (lf 106115288719513)) (node (lf 999920077649821850) (lf 7674521149379438624776) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 2089087) (lf 107764488110136) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140077751713934) (lf 9371846792941266337816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664705601592) (lf 8855355995265201438784) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 972891879862042662) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 1071975469710950438) (lf 90117)) (node (lf 1315106070263537668) (lf 117657945423896) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 869299194305118384) (lf 139650862661696) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449927751) (lf 7674512144379207122956) (lf 7449927751) (lf 7449927751))) (node (node (lf 84122371432583) (lf 3318163) (lf 8707908145663846449220) (lf 84122371432583)) (node (lf 91277957943850287122169870) (lf 131951999451166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262142083443769480) (lf 747682759824424974) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855504637150434525356) (lf 127552879132686) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9346855575561) (lf 86871082516496) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 7895990184446622285868) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080987069898621072) (lf 1044926383417786406) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577880243) (lf 90170020102166) (lf 16577880243) (lf 16577880243))) (node (node (lf 84023517546404981246148614) (lf 6641539518842936737816) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 8855355985369596788782) (lf 12416622745) (lf 12416622745)) (node (lf 6510338135) (lf 107761266884616) (lf 6510338135) (lf 6510338135)) (node (lf 115457101795695841518534718) (lf 129754720993336) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 972886382974910512) (lf 1409392645)) (node (lf 126456052433063) (lf 131951999451166) (lf 126456052433063) (lf 126456052433063)) (node (lf 125357748953220) (lf 8855401037858544992332) (lf 125357748953220) (lf 125357748953220)) (node (lf 1908841) (lf 129751768203276) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3195245) (lf 1044953874765250640) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 105564793733166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124497688531386380) (lf 891797948303196180) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1080995317913796782) (lf 7231799298206673846292) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 97316511015049) (lf 6715389541134645952528) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702859460757) (lf 9371765739143089799212) (lf 134702859460757) (lf 134702859460757)) (node (lf 12617996332616565440534) (lf 891820488761327684) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13798732086116386258998) (lf 7305739397988488773654) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7896026205551489900690) (lf 117657945423896) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564827) (lf 7527136372163099492404) (lf 1564827) (lf 1564827)) (node (lf 193522637217886) (lf 972874285662470152) (lf 193522637217886) (lf 193522637217886)) (node (lf 3219847) (lf 130855172161606) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7231862348606289805445) (lf 3506497) (lf 1044931879163985968) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 95668115193886) (lf 59926672416781) (lf 59926672416781)) (node (lf 40136939708425) (lf 828747552714588168) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 972874285930905612) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787525) (lf 3416479) (lf 127557845385320) (lf 112709673787525)) (node (lf 132503030849709) (lf 112162400469046) (lf 132503030849709) (lf 132503030849709)) (node (lf 8117504253868195217548) (lf 11007123492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722695761) (lf 9933160468) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 6715425569931664982032) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 117659287601196) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 1044949473161969744) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372058511608756486326) (lf 107763145932836) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 119307280507017) (lf 7527055291976643887128) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548469) (lf 9371909858729212428340) (lf 1548469) (lf 1548469)) (node (lf 1892581) (lf 7674737322161552801800) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 129757942218856) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134610055) (lf 3539277) (lf 118759604879416) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 8855256897381701435422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119310502125705) (lf 792718755963994124) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175177963) (lf 9076734909961325903884) (lf 16175177963) (lf 16175177963))) (node (node (lf 81604190059559036492267526) (lf 6641512492847125954576) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3557187603) (lf 1671244) (lf 3557187603) (lf 3557187603)) (node (lf 12396716465226405969936) (lf 747687708499165220) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507191877809) (lf 972885281584218132) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 83572884127876) (lf 7527172381168909221904) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653868811560468630) (lf 100067235512366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558312547588390986) (lf 6493920521460625080328) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 134155989614776) (lf 135251071254566) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 19059408908) (lf 100065759117336) (lf 19059408908) (lf 19059408908)) (node (lf 17114341567) (lf 131953610063926) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 8707908112678497615880) (lf 6778560549) (lf 6778560549)) (node (lf 3440925) (lf 8781532974780047196196) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 7674674293757002055728) (lf 1106053)) (node (lf 98967590576260) (lf 8855401009271242670104) (lf 98967590576260) (lf 98967590576260)) (node (lf 106115490054320) (lf 9372026958916594040896) (lf 106115490054320) (lf 106115490054320)) (node (lf 6912794663) (lf 82472767504396) (lf 6912794663) (lf 6912794663))) (node (node (lf 110510650499205) (lf 3473761) (lf 972891882009526342) (lf 110510650499205)) (node (lf 105015240155303) (lf 9372026940224896368670) (lf 105015240155303) (lf 105015240155303)) (node (lf 15772262603) (lf 936833944174329870) (lf 15772262603) (lf 15772262603)) (node (lf 69826438324271) (lf 7231862345302922264590) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 44531361898505) (lf 95667175669776) (lf 44531361898505) (lf 44531361898505)) (node (lf 93089501971846011145191444) (lf 7084360466799689891884) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 91269868027942) (lf 16309215443) (lf 16309215443)) (node (lf 2007283) (lf 107762206408726) (lf 2007283) (lf 2007283))) (node (node (lf 87421443301511) (lf 86871619387416) (lf 87421443301511) (lf 87421443301511)) (node (lf 1007677) (lf 139649654702126) (lf 1007677) (lf 1007677)) (node (lf 6376054815) (lf 127552476479496) (lf 6376054815) (lf 6376054815)) (node (lf 140204243140798) (lf 108864805060676) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 4630683653) (lf 3178809) (lf 8560226095687728234544) (lf 4630683653)) (node (lf 3154485291) (lf 6715389548831227346974) (lf 3154485291) (lf 3154485291)) (node (lf 1468229558448218118) (lf 139652339056726) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1621353597059760200) (lf 6125057699778824273932) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1155085) (lf 3285391) (lf 118761215492176) (lf 1155085)) (node (lf 62125695688749) (lf 117659421818926) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724082829) (lf 1071941933398343700) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 90169885884436) (lf 1974385) (lf 1974385))) (node (node (lf 114908697043081) (lf 94567664025616) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424759956) (lf 7896071249239915102252) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 1071964473856475204) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 8560172038198548529174) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 6641602569237720039448) (lf 1253401) (lf 1253401)) (node (lf 855787295240175770) (lf 9371810779537410097204) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123709890961617) (lf 7305739390291907379208) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326211) (lf 127557308317776) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 7305793459875714990136) (lf 2617319431)) (node (lf 90673421238059478307651620) (lf 6715425577628246376478) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874309) (lf 118757658787848) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772246187) (lf 7305739392490930634764) (lf 15772246187) (lf 15772246187))) (node (node (lf 918813498284261508) (lf 3441023) (lf 1099009165458571374) (lf 918813498284261508)) (node (lf 106114751766673) (lf 139650191573046) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898083468) (lf 12349300792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722499121) (lf 8560081965106489327636) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7748434236364146507923) (lf 8855247882485865283600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 9371909854331165917228) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509721) (lf 127557845606504) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577798361) (lf 127554355527716) (lf 16577798361) (lf 16577798361))) (node (node (lf 119309428007049) (lf 9371729699350954491928) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592303) (lf 105565330604086) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 891787501600555016) (lf 1990887) (lf 1990887)) (node (lf 3211535) (lf 130857722298476) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355901063) (lf 3391829) (lf 8781541999571487998020) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 7896071241543333707806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455598217) (lf 936833944040112140) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726061) (lf 1098997065730392076) (lf 15906726061) (lf 15906726061))) (node (node (lf 87420906365063) (lf 7526956208386795044880) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148170899) (lf 1753174) (lf 12148170899) (lf 12148170899)) (node (lf 114912724066449) (lf 891802896575283236) (lf 114912724066449) (lf 114912724066449)) (node (lf 132506789224625) (lf 7674737328758622568468) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 98966248267908) (lf 112159850332176) (lf 98966248267908) (lf 98966248267908)) (node (lf 35737953558553) (lf 7379562416274619760686) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 7674512142180183867400) (lf 1810587) (lf 1810587)) (node (lf 16443613373) (lf 114361021104176) (lf 16443613373) (lf 16443613373))) (node (node (lf 1288081174635470870) (lf 7379562404179991855128) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12819226783) (lf 9372026953419035902006) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 78074720927756) (lf 15638241445) (lf 15638241445)) (node (lf 3359007) (lf 1071975469576732708) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 7305793455477668479024) (lf 1204359)) (node (lf 1026919682631049348) (lf 95668115193886) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5167947781) (lf 9371864833728054919240) (lf 5167947781) (lf 5167947781)) (node (lf 15638257831) (lf 91268860657676) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379382255801213173892) (lf 3162467) (lf 1044953874094161990) (lf 7379382255801213173892)) (node (lf 131403384971407) (lf 109962706092076) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388921925) (lf 1107970730014720014) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090799) (lf 792711608333107214) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 44533509398541) (lf 109960827043856) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322573477) (lf 7896017206044386557996) (lf 134702322573477) (lf 134702322573477)) (node (lf 7852302357) (lf 118759068229680) (lf 7852302357) (lf 7852302357)) (node (lf 2007221) (lf 127553416003606) (lf 2007221) (lf 2007221))) (node (node (lf 118207768879239) (lf 94568200896536) (lf 118207768879239) (lf 118207768879239)) (node (lf 417835) (lf 9372026949020989390894) (lf 417835) (lf 417835)) (node (lf 15101321375) (lf 135249057988616) (lf 15101321375) (lf 15101321375)) (node (lf 70927023743041) (lf 129755526299716) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 1044953872617766960) (lf 11074084997)) (node (lf 11745452171) (lf 7895981169550786134046) (lf 11745452171) (lf 11745452171)) (node (lf 126458200129735) (lf 107762542403652) (lf 126458200129735) (lf 126458200129735)) (node (lf 132506789404873) (lf 8707601870102859120652) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217707533) (lf 3482023) (lf 1044949471350030416) (lf 42334217707533)) (node (lf 35737416605713) (lf 105565196386356) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323589) (lf 747682760361295894) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856946225) (lf 107762072190996) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 936828446616682632) (lf 6715398548333900709904) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1499191) (lf 109962706092076) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 936857584546742342) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 8560226081394077073430) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 94568200896536) (lf 31337759285257) (lf 31337759285257)) (node (lf 532541) (lf 112162266251316) (lf 532541) (lf 532541)) (node (lf 123709958095056) (lf 7305793433487435923464) (lf 123709958095056) (lf 123709958095056)) (node (lf 3514795) (lf 135253889826896) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 8781532985775163473976) (lf 4764852231)) (node (lf 130304007577771) (lf 7896017198347805163550) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614661) (lf 85221279006728) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129722662989) (lf 8707745985290935238668) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 918828891648401540) (lf 3178881) (lf 8781713156148537688168) (lf 918828891648401540)) (node (lf 864788446912544912) (lf 131954281152576) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 44535388905489) (lf 1769627) (lf 44535388905489) (lf 44535388905489)) (node (lf 70926083956785) (lf 7231952420594004721684) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 3556974613) (lf 7527091316375616405520) (lf 3556974613) (lf 3556974613)) (node (lf 135801968418967) (lf 7379508373079091216430) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101272265) (lf 1071984265065775208) (lf 15101272265) (lf 15101272265)) (node (lf 16443580601) (lf 135250937036836) (lf 16443580601) (lf 16443580601))) (node (node (lf 7969822186296669536392) (lf 7527082313574408159256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228309023) (lf 109963377180726) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 9076734907762302648328) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 15972958318) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13745036271623) (lf 3408215) (lf 8560226106682844512324) (lf 13745036271623)) (node (lf 61026184060971) (lf 109961766567966) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107668971721) (lf 1071941932861472780) (lf 128107668971721) (lf 128107668971721)) (node (lf 132507057823917) (lf 82472901722126) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938911367) (lf 9371630615761105649680) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308920467) (lf 131955757547606) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353737) (lf 1071946881670430756) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919390896) (lf 8707800032884510294036) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 30238650343447) (lf 117657408552976) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719541) (lf 8855301942174068244526) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 82472499068936) (lf 1728715) (lf 1728715)) (node (lf 16376365244) (lf 130853695766576) (lf 16376365244) (lf 16376365244))) (node (node (lf 999886538786652302) (lf 8855301930079440338968) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581121) (lf 9371846814931498893376) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 8559928838321111941132) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 9076590809066900946982) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 872488965) (lf 3178801) (lf 8707746005082144538672) (lf 872488965)) (node (lf 1324114369164140550) (lf 109961766567966) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 112713432342661) (lf 139651399532616) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781959) (lf 108861046964236) (lf 16577781959) (lf 16577781959))) (node (node (lf 900803498022609028) (lf 3211625) (lf 118760544403526) (lf 900803498022609028)) (node (lf 8781505959783715651750) (lf 131952938975276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 738675560972320788) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 118756786307086) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10035389090457605734408) (lf 131951059927056) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702591025317) (lf 7527091331768779194412) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 882806692436803640) (lf 1761367) (lf 1761367)) (node (lf 69826975260759) (lf 10067378198) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 100615985488007) (lf 105563317338136) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 7896026217641687826484) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 6789194527430081380360) (lf 1843297) (lf 1843297)) (node (lf 1729453183866896448) (lf 114362497499206) (lf 1729453183866896448) (lf 1729453183866896448)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 118759068008496) (lf 13221601413)) (node (lf 26941055131661) (lf 6715398556030482104350) (lf 26941055131661) (lf 26941055131661)) (node (lf 126458200121478) (lf 698140414741495816) (lf 126458200121478) (lf 126458200121478)) (node (lf 16175145161) (lf 8707610877302113878028) (lf 16175145161) (lf 16175145161))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 1098992666878574672) (lf 81000834017446539126980612)) (node (lf 11216124826914795126800) (lf 131953475846196) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130306960629957) (lf 936833944711200790) (lf 130306960629957) (lf 130306960629957)) (node (lf 70926084202577) (lf 127553281785876) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 936845489248239752) (lf 95667175669776) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 65424767508503) (lf 7896125292435443646508) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 1098987171132375110) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805995245751) (lf 118757323178006) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1261038683667202056) (lf 6641611576436974796824) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12953559221) (lf 117659824472116) (lf 12953559221) (lf 12953559221)) (node (lf 876645) (lf 8707745983091911983112) (lf 876645) (lf 876645)) (node (lf 3227913) (lf 15973679214) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3342663) (lf 8560181064089500958776) (lf 9597689991)) (node (lf 130304007577765) (lf 7379517371482252951582) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311039013063) (lf 10403020812) (lf 119311039013063) (lf 119311039013063)) (node (lf 110016382146554406048989228) (lf 8707754992490189996044) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 25839664226311) (lf 5829855753602429288464) (lf 25839664226311) (lf 25839664226311)) (node (lf 1080969475564880016) (lf 117661166649416) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 62128917192777) (lf 16510050422) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107217) (lf 8560117993903508357140) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 434197) (lf 7527136352371890192400) (lf 434197) (lf 434197)) (node (lf 9076653869361651925158) (lf 9371756733043346669614) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905540248) (lf 76974940848136) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 135256306679992) (lf 108862791794726) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1269907) (lf 8855247886883911794712) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 7896125297933001785398) (lf 8523341855) (lf 8523341855)) (node (lf 7315693637) (lf 1071975467697684488) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 972874287541518372) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740205138888510980100) (lf 3359067) (lf 1062968272469459012) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 7896125284738862252062) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769540) (lf 698139315632504846) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676941) (lf 96766553096206) (lf 15906676941) (lf 15906676941))) (node (node (lf 783713206245908618) (lf 6641539514444890226704) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339638579221) (lf 6715398563727063498796) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080987069898653896) (lf 882796796832153638) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16577896691) (lf 1071975468502990868) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327059) (lf 9372026932528314974224) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526455) (lf 8855337970971087274030) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 972859992011096072) (lf 15101305037) (lf 15101305037)) (node (lf 70927023792239) (lf 108863999754296) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1351717) (lf 112160387203096) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705601584) (lf 9371864829330008408128) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7449944167) (lf 6051198665889813790732) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 8707800042780114944038) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 118758396919846) (lf 90119)) (node (lf 99517413499013) (lf 123155503644696) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304824) (lf 8855401031261475225664) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449927719) (lf 972858892767887372) (lf 7449927719) (lf 7449927719))) (node (node (lf 110510650499207) (lf 3375457) (lf 9076843027138708570180) (lf 110510650499207)) (node (lf 97318524510375) (lf 139648580960286) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262142083443753096) (lf 792718756098211854) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1957999) (lf 130851414065166) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 8855148803294062952464) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864357) (lf 8855220876281263800364) (lf 64325255864357) (lf 64325255864357)) (node (lf 8855446076609772716176) (lf 1071947981182058534) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1108019665060905138) (lf 91269531746326) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 87421443301523) (lf 6715326495137909162008) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526425) (lf 9371864819434403758126) (lf 12953526425) (lf 12953526425)) (node (lf 8523620447) (lf 108860778528776) (lf 8523620447) (lf 8523620447)) (node (lf 140203773386943) (lf 130854232637496) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 8781541988576371720240) (lf 2483134469)) (node (lf 126455515504774) (lf 139648580960286) (lf 126455515504774) (lf 126455515504774)) (node (lf 125358017388676) (lf 9371909871923351961676) (lf 125358017388676) (lf 125358017388676)) (node (lf 13282160193960349040712) (lf 130851279847436) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624270987) (lf 3244397) (lf 1062968273274765392) (lf 13624270987)) (node (lf 1450033) (lf 109962840309806) (lf 1450033) (lf 1450033)) (node (lf 12249124497688531337228) (lf 936833944576983060) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1144046262788374702) (lf 7305586274501646270484) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 114908697059465) (lf 7084324422609508073488) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322458773) (lf 7379562415175108132908) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856248672278) (lf 936856485035114564) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13798732086115580952630) (lf 7674674279463350894614) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7896026202252887867526) (lf 131951596797976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466539) (lf 105565196386356) (lf 1466539) (lf 1466539)) (node (lf 1585337444088922192) (lf 8560081958509419560968) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3227907) (lf 135253218738246) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3522881) (lf 8781713125362212110384) (lf 1105927)) (node (lf 59927477723173) (lf 7895990176750040891422) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874311) (lf 882790748243132424) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 8560081960708442816524) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552868493) (lf 3359103) (lf 1071986468182671468) (lf 112711552868493)) (node (lf 106114751783057) (lf 1490998) (lf 106114751783057) (lf 106114751783057)) (node (lf 8707800064226900869260) (lf 11006861348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722695729) (lf 738671711339446292) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161191059) (lf 7084360451406527102992) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 131952938975276) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 1071971070926241872) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577896681) (lf 108862657576996) (lf 16577896681) (lf 16577896681))) (node (node (lf 119309428007063) (lf 95667712540696) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548461) (lf 9371954894725486215220) (lf 1548461) (lf 1548461)) (node (lf 1925349) (lf 972886380290555912) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 130857453863016) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208351879) (lf 3178833) (lf 7674737355146901635140) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 9371765731446508404766) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147913) (lf 828747552983023628) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873101) (lf 936825696897597452) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9961448974183116652550) (lf 6715299469142098378768) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7717953587) (lf 117661435084876) (lf 7717953587) (lf 7717953587)) (node (lf 12396716473473078722576) (lf 792723704772952100) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057856721) (lf 8560172037099036901396) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 98966248267922) (lf 109960827043856) (lf 98966248267922) (lf 98966248267922)) (node (lf 1515577) (lf 7896026214343152943150) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 6789068426640514777096) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 11141120038) (lf 1040507) (lf 1040507))) (node (node (lf 156134677839884) (lf 7896026202248525037592) (lf 156134677839884) (lf 156134677839884)) (node (lf 12819292335) (lf 139650191573046) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 9003056017858387312648) (lf 15906709733) (lf 15906709733)) (node (lf 3473693) (lf 972886382169604132) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 972878686393401392) (lf 1138821)) (node (lf 125356406571173) (lf 9371909843336049639448) (lf 125356406571173) (lf 125356406571173)) (node (lf 1613893) (lf 112163608428616) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 7231799293808627335180) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187370117) (lf 3490145) (lf 8560226107782356140102) (lf 110511187370117)) (node (lf 97318524477583) (lf 95669054717996) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980235) (lf 118757658837006) (lf 13758980235) (lf 13758980235)) (node (lf 69826438291503) (lf 7305649321597894688782) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 44533509398543) (lf 98965710602256) (lf 44533509398543) (lf 44533509398543)) (node (lf 93091568025198314593337364) (lf 7379508371979579588652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 882802294390292528) (lf 14430134419) (lf 14430134419)) (node (lf 16443662517) (lf 108861718052886) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615985504407) (lf 7895918115857467949080) (lf 100615985504407) (lf 100615985504407)) (node (lf 516147) (lf 8855401021365870575662) (lf 516147) (lf 516147)) (node (lf 8523603999) (lf 129751499767816) (lf 8523603999) (lf 8523603999)) (node (lf 140203706269886) (lf 114362363281476) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 4630814725) (lf 3211577) (lf 8707800048277673082928) (lf 4630814725)) (node (lf 11745468587) (lf 7084324430306089467934) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504451858438) (lf 139654083887216) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1621357445551800392) (lf 7305649320498383061004) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 3020005387) (lf 3309935) (lf 8707908152260916215888) (lf 3020005387)) (node (lf 35737416622097) (lf 131953073193006) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886871749) (lf 10403102742) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946281) (lf 91269397528596) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114910844559501) (lf 8855211853688846254096) (lf 114910844559501) (lf 114910844559501)) (node (lf 9002839869819446395028) (lf 8855301941074556616748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 1098986071620747332) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783975) (lf 7674737329858134196246) (lf 17114783975) (lf 17114783975))) (node (node (lf 13745439023113) (lf 6715389545532692463640) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 7527172400960118521908) (lf 1548349) (lf 1548349)) (node (lf 1013431976714764496) (lf 7674674271766769500168) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3350935) (lf 129756331606096) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 7674728341350577111096) (lf 4764803079)) (node (lf 90673421238059478307651596) (lf 7084360459103108497438) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120437257) (lf 1044920334828765192) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458493610) (lf 828739305840508940) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 1108016364713328750) (lf 7527046280383705464964)) (node (lf 132504104607917) (lf 109964048269376) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712209) (lf 13154607172) (lf 1712209) (lf 1712209)) (node (lf 70926084153425) (lf 8781442893991406600212) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1220629) (lf 9371756716550672252944) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 9372026947921477763116) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 130856380489838) (lf 14564384969) (lf 14564384969)) (node (lf 16577798329) (lf 129753378816036) (lf 16577798329) (lf 16577798329))) (node (node (lf 828746454143238280) (lf 6715425574329711493144) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592287) (lf 7896071254737473241142) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 972891877848776712) (lf 1990891) (lf 1990891)) (node (lf 3244303) (lf 135255768875116) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13356032135) (lf 3424597) (lf 9076689904751377694788) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 8855301933377975222302) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668906181) (lf 118757658820620) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307900154029) (lf 118756652089356) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96216999387271) (lf 83572547584016) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308936883) (lf 1835104) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353741) (lf 118758262923300) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587536) (lf 972886381095862292) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1237015) (lf 8265060158517142978576) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 7527136368864564609070) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 972858892499451912) (lf 1827027) (lf 1827027)) (node (lf 16443482301) (lf 14496956464) (lf 16443482301) (lf 16443482301))) (node (node (lf 1288081174635470862) (lf 7527136356769936703512) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 17114325167) (lf 7527172407557188288576) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 6051171644292049518604) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 118758262702116) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3522861) (lf 7674728336952530599984) (lf 1204363)) (node (lf 1368103) (lf 98966650126366) (lf 1368103) (lf 1368103)) (node (lf 55530505150469) (lf 117661166649416) (lf 55530505150469) (lf 55530505150469)) (node (lf 16577847527) (lf 96766418878476) (lf 16577847527) (lf 16577847527))) (node (node (lf 900799099506311300) (lf 3195235) (lf 1062968272603676742) (lf 900799099506311300)) (node (lf 131404458746023) (lf 112161729380396) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388921869) (lf 698140415546802196) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735783) (lf 8781532962685419290638) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44533509398537) (lf 112159850332176) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322573461) (lf 8855247897879028072492) (lf 134702322573461) (lf 134702322573461)) (node (lf 186924762021956) (lf 1044931880975925296) (lf 186924762021956) (lf 186924762021956)) (node (lf 16443547829) (lf 129752439291926) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782161559) (lf 95667712540696) (lf 118209782161559) (lf 118209782161559)) (node (lf 11585104751533025017898) (lf 7084369478396991160372) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 17114587351) (lf 9127854088) (lf 17114587351) (lf 17114587351)) (node (lf 70927023611969) (lf 130855037943876) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13221568645) (lf 3473723) (lf 1062968271127281712) (lf 13221568645)) (node (lf 15772016811) (lf 8855211861385427648542) (lf 15772016811) (lf 15772016811)) (node (lf 117661167575174) (lf 698134917183275016) (lf 117661167575174) (lf 117661167575174)) (node (lf 15638257865) (lf 6494001588452941152268) (lf 15638257865) (lf 15638257865))) (node (node (lf 3020005381) (lf 3539315) (lf 8781713142954398154832) (lf 3020005381)) (node (lf 62126769446957) (lf 109963242962996) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724033677) (lf 792718756635082774) (lf 114912724033677) (lf 114912724033677)) (node (lf 70926084202601) (lf 108861583835156) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7674638247921714299016) (lf 7084333429808762830864) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339772796951) (lf 8855337969871575646252) (lf 31339772796951) (lf 31339772796951)) (node (lf 118211661586583) (lf 118760544624710) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 8707800033984021921814) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261021641035644936) (lf 7895981166252251250712) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4094074925) (lf 7896125296833490157620) (lf 4094074925) (lf 4094074925)) (node (lf 123709958062288) (lf 7674728314962298044424) (lf 123709958062288) (lf 123709958062288)) (node (lf 3547567) (lf 13959692368) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3211591) (lf 9076680890955053170744) (lf 2617434119)) (node (lf 130303739125925) (lf 8855247890182446678046) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125765) (lf 698136016963354636) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722466349) (lf 8781532961585907662860) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 3211649) (lf 1062977063999078504) (lf 1171471)) (node (lf 1080969475564880044) (lf 139650862661696) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62128917192781) (lf 15570526312) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225344864161882050265136) (lf 7305739396888977145876) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 204821) (lf 100065222246416) (lf 204821) (lf 204821)) (node (lf 105015642742935) (lf 98967723868206) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622395033) (lf 1108013062084804712) (lf 123709622395033) (lf 123709622395033)) (node (lf 16443449529) (lf 11006902308) (lf 16443449529) (lf 16443449529))) (node (node (lf 972878684850667656) (lf 98966247473176) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8523341879) (lf 7896107283534492270646) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 936823497874341896) (lf 7852597349) (lf 7852597349)) (node (lf 3162391) (lf 135256305746036) (lf 3162391) (lf 3162391)))) (node (node (node (lf 40133852274697) (lf 3424599) (lf 9076734940747651481668) (lf 40133852274697)) (node (lf 26941189316623) (lf 7896107270340352737310) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311039013001) (lf 1098963530625744908) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175177933) (lf 6051207674188580175886) (lf 16175177933) (lf 16175177933))) (node (node (lf 6420178585566483398790) (lf 86871082516496) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1089971177462849682) (lf 139652339056726) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123709085524113) (lf 1098968479434702884) (lf 123709085524113) (lf 123709085524113)) (node (lf 1085498367650955440) (lf 936830094944108564) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 47830836387863) (lf 123154966773776) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107974297) (lf 9371810776238875213870) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728667) (lf 7231799291609604079624) (lf 1728667) (lf 1728667)) (node (lf 15839494332) (lf 135251742343216) (lf 15839494332) (lf 15839494332))) (node (node (lf 999903581552459926) (lf 9371810764144247308312) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 70922862534705) (lf 112163071557696) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443547813) (lf 8707502790911056789516) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 972885282792177702) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1409359877) (lf 3211569) (lf 8781532981377116962864) (lf 1409359877)) (node (lf 100617059360903) (lf 112160789856286) (lf 100617059360903) (lf 100617059360903)) (node (lf 125358017413317) (lf 117661435084876) (lf 125358017413317) (lf 125358017413317)) (node (lf 16577781927) (lf 114358605185036) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3228009) (lf 8707908146763358076998) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 139649520484396) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162573) (lf 747682760227078164) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452463) (lf 82473304375316) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 79724190736521) (lf 139647641436176) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025301) (lf 100067101294636) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003799) (lf 891813891691561016) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975162455) (lf 6494001593950499291158) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118209782210711) (lf 109961363914776) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548443) (lf 8855256909476329340980) (lf 1548443) (lf 1548443)) (node (lf 70925010329681) (lf 7231916385199915925512) (lf 70925010329681) (lf 70925010329681)) (node (lf 3162371) (lf 14497136710) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 8707908134668730171440) (lf 11074183301)) (node (lf 59926403964965) (lf 7084333437505344225310) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 10402988040) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 6789194529629104635916) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95117487743115) (lf 3449251) (lf 1107999866133332048) (lf 95117487743115)) (node (lf 11216124835161333678096) (lf 139650057355316) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 121509793800333) (lf 118757658902550) (lf 121509793800333) (lf 121509793800333)) (node (lf 70926084202545) (lf 129752305074196) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1204243) (lf 7895990169053459496976) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 8265060173910305767468) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 1107994370387132486) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310323415) (lf 8707908120375079010326) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 84122774184073) (lf 6715398552731947221016) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 123157382692916) (lf 12953559213) (lf 12953559213)) (node (lf 942183) (lf 9002893888271801679880) (lf 942183) (lf 942183)) (node (lf 3260681) (lf 16376332404) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134560903) (lf 3375437) (lf 8560226100085774745656) (lf 10134560903)) (node (lf 130304007577741) (lf 7527091324072197799966) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035271) (lf 9396248588) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429734148749316948012) (lf 972891878117212172) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 25840603766799) (lf 83572547584016) (lf 25840603766799) (lf 25840603766799)) (node (lf 1080969475564863632) (lf 123158724870216) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53331750363153) (lf 16509788278) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107185) (lf 828743703887020052) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99516071190675) (lf 105562780467216) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 7084369475098456277038) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 972854494452875272) (lf 778323) (lf 778323)) (node (lf 135256306548920) (lf 114360350015526) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1269899) (lf 9371756720948718764056) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 8855355989767643299894) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 1098997065461956616) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 7305793448880598712356) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740205143286557491204) (lf 3391835) (lf 1071975471724216388) (lf 9740205143286557491204)) (node (lf 34637770711055) (lf 8855355976573503766558) (lf 34637770711055) (lf 34637770711055)) (node (lf 7969930299079227113608) (lf 698140415144149006) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676909) (lf 108861181181966) (lf 15906676909) (lf 15906676909))) (node (node (lf 783713206245908614) (lf 6715326490739862650896) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 29140480991253) (lf 7084333445201925619756) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229187940496) (lf 891803996086911014) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443662547) (lf 1108004265522020372) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836371475) (lf 86871619387416) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416639129) (lf 9371846805035894243374) (lf 12416639129) (lf 12416639129)) (node (lf 1843421) (lf 8559964864919107715080) (lf 1843421) (lf 1843421)) (node (lf 115457138711704186634747998) (lf 114361557975096) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 29140078338053) (lf 7896125281440327368728) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806492703664705568816) (lf 117660629778496) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7986815079) (lf 6493920523659648335884) (lf 7986815079) (lf 7986815079)) (node (lf 3260709) (lf 936839990548758566) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155659) (lf 3227943) (lf 8707908129171172032550) (lf 155659)) (node (lf 125906229502117) (lf 131951596797976) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624304816) (lf 9371909865326282195008) (lf 106115624304816) (lf 106115624304816)) (node (lf 7986798663) (lf 8559955859918876213260) (lf 7986798663) (lf 7986798663))) (node (node (lf 110511187370119) (lf 3408225) (lf 1044942874280263748) (lf 110511187370119)) (node (lf 97318524510351) (lf 8855401012569777553438) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663051) (lf 882790748645785614) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 135249460641806) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 44531361898509) (lf 9371657637358869921808) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864341) (lf 9371729710346070769708) (lf 64325255864341) (lf 64325255864341)) (node (lf 712787) (lf 1098969578946330662) (lf 712787) (lf 712787)) (node (lf 2007157) (lf 96767089967126) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834835) (lf 7084261376612771282968) (lf 100615582834835) (lf 100615582834835)) (node (lf 864792845495992472) (lf 117659421818926) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510338079) (lf 114358336749576) (lf 6510338079) (lf 6510338079)) (node (lf 140204243271902) (lf 135252279214136) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 891809491833110576) (lf 4630618117)) (node (lf 126456052375686) (lf 6420241643651337650206) (lf 126456052375686) (lf 126456052375686)) (node (lf 1630279) (lf 9372026965513663807564) (lf 1630279) (lf 1630279)) (node (lf 1621357445551800420) (lf 135249326424076) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13624500363) (lf 3162479) (lf 1071975472529522768) (lf 13624500363)) (node (lf 35737416622125) (lf 112161863598126) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082885) (lf 118757658886164) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144046262788341934) (lf 7674521155976508391444) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 114910844559503) (lf 7379472327789397770256) (lf 114910844559503) (lf 114910844559503)) (node (lf 6936804533563976614036) (lf 7527136367765052981292) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 118760410406980) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783987) (lf 7305793441184017317910) (lf 17114783987) (lf 17114783987))) (node (node (lf 7896026205551489900678) (lf 139648178307096) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466523) (lf 7896071253637961613364) (lf 1466523) (lf 1466523)) (node (lf 193522637217872) (lf 8781442887394336833544) (lf 193522637217872) (lf 193522637217872)) (node (lf 3260675) (lf 13288603718) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1062946277673500720) (lf 1006706695)) (node (lf 59926403915789) (lf 8855220868584682405918) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 891797947497889800) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 8707655913298387664908) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 3383707) (lf 1099008065946943596) (lf 112711552835717)) (node (lf 132504104607919) (lf 117659958689846) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854109071898132620) (lf 11141341222) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 70926084186193) (lf 7231916391796985692180) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 12013723795) (lf 7527082309176361648144) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 139649520484396) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 1107999867945271376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896665) (lf 114360215797796) (lf 16577896665) (lf 16577896665))) (node (node (lf 101715094446217) (lf 7895990173451506008088) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 9372026952319524274228) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 8560181037701221892104) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 135255500439656) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3211601) (lf 972886384317087812) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 7527136360068471586846) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311039013061) (lf 882790748511567884) (lf 119311039013061) (lf 119311039013061)) (node (lf 132507057873069) (lf 1044953870201847820) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87420906365067) (lf 7084234350616960499728) (lf 87420906365067) (lf 87420906365067)) (node (lf 11289920813158069854226) (lf 131955086458956) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 123709085556937) (lf 828752501791981604) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856689) (lf 8781532965983954173972) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 810731505810817156) (lf 8855337954478412857360) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953558581) (lf 8855256906177794457646) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 7231790284410349322248) (lf 1810643) (lf 1810643)) (node (lf 1007731) (lf 107763951239216) (lf 1007731) (lf 1007731))) (node (node (lf 1302559) (lf 8855256894083166552088) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 8855401025763917086774) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 9076842994153359736840) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 8560181053094384680996) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 8560118009296671146032) (lf 1204357)) (node (lf 125355869642884) (lf 9372026936926361485336) (lf 125355869642884) (lf 125355869642884)) (node (lf 5167980613) (lf 7896125307828606435400) (lf 5167980613) (lf 5167980613)) (node (lf 16577798375) (lf 7305586270103599759372) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187435657) (lf 3514795) (lf 9076734941847163109446) (lf 110511187435657)) (node (lf 131403519221927) (lf 98967589650476) (lf 131403519221927) (lf 131403519221927)) (node (lf 128656552321162) (lf 1044920335231418382) (lf 128656552321162) (lf 128656552321162)) (node (lf 13503521126143666995246) (lf 8560027918612425900046) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 26939175837705) (lf 100065222246416) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973740197) (lf 7527082324569524437036) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309182611) (lf 891809493645049904) (lf 16309182611) (lf 16309182611)) (node (lf 16443662517) (lf 114359276273686) (lf 16443662517) (lf 16443662517))) (node (node (lf 118208171548823) (lf 8855148807692109463576) (lf 118208171548823) (lf 118208171548823)) (node (lf 516139) (lf 9371909855430677545006) (lf 516139) (lf 516139)) (node (lf 15101321431) (lf 130851011411976) (lf 15101321431) (lf 15101321431)) (node (lf 1148553160883421374) (lf 14497120324) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 9463472261) (lf 3277113) (lf 8781587024572645507120) (lf 9463472261)) (node (lf 11611234443) (lf 7527046288075924013086) (lf 11611234443) (lf 11611234443)) (node (lf 127008023060679) (lf 9372026971011221946454) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621357445551784008) (lf 7674584201973245181964) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 3020038157) (lf 3375473) (lf 8781695128555888640080) (lf 3020038157)) (node (lf 62126769446959) (lf 139649654702126) (lf 62126769446959) (lf 62126769446959)) (node (lf 112713566560397) (lf 10067337238) (lf 112713566560397) (lf 112713566560397)) (node (lf 70926084202605) (lf 96766955749396) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 114910844559497) (lf 9371720687753653223440) (lf 114910844559497) (lf 114910844559497)) (node (lf 9002857884217955877012) (lf 9371810775139363586092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 1107993270875504708) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783959) (lf 8560181045397803286550) (lf 17114783959) (lf 17114783959))) (node (node (lf 31337759301653) (lf 7084324427007554584600) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575925) (lf 109963242962996) (lf 4362575925) (lf 4362575925)) (node (lf 1013431976714764496) (lf 972878683709046792) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3449251) (lf 130855843250256) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543626759) (lf 3293509) (lf 972885284000137272) (lf 1543626759)) (node (lf 90673421238057828838834188) (lf 7527082316872943042590) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259970569) (lf 1071941932593037320) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 972885281047347212) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401546) (lf 3506559) (lf 130856380268654) (lf 918828891648401546)) (node (lf 132503030833297) (lf 112163071557696) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750395977) (lf 13288824902) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084153393) (lf 9076590799171296296980) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 3556941843) (lf 7084369458605781860368) (lf 3556941843) (lf 3556941843)) (node (lf 135802102669463) (lf 6715425586424339398702) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441666201) (lf 134154915373172) (lf 119311441666201) (lf 119311441666201)) (node (lf 16577667257) (lf 130852890460196) (lf 16577667257) (lf 16577667257))) (node (node (lf 972861642219094152) (lf 7084360455804573614104) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8523358271) (lf 8855301946572114755638) (lf 8523358271) (lf 8523358271)) (node (lf 133056612319460) (lf 8560226073697495678984) (lf 133056612319460) (lf 133056612319460)) (node (lf 3408145) (lf 15838740588) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7305658333200028598407) (lf 3539285) (lf 891820486949388356) (lf 7305658333200028598407)) (node (lf 1433647) (lf 9371810767442782191646) (lf 1433647) (lf 1433647)) (node (lf 119310502109321) (lf 1044920335097200652) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177957) (lf 8707908114877520871436) (lf 16175177957) (lf 16175177957))) (node (node (lf 96217938927759) (lf 7895891089861657165840) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282388627) (lf 1966192) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 1044925283906158628) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367919587504) (lf 8560181044298291658772) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 17044108140563) (lf 8855355968876922372112) (lf 17044108140563) (lf 17044108140563)) (node (lf 1405154423445291032) (lf 105564793733166) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1827019) (lf 8559955857719852957704) (lf 1827019) (lf 1827019)) (node (lf 16376496348) (lf 127555160834096) (lf 16376496348) (lf 16376496348))) (node (node (lf 105014031999119) (lf 105563317338136) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325151) (lf 109964048269376) (lf 17114325151) (lf 17114325151)) (node (lf 15906676933) (lf 7231763265011608305676) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 8707908128071660404772) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 80273610948740) (lf 3359023) (lf 972885283463266352) (lf 80273610948740)) (node (lf 1324087980348203014) (lf 100066161770526) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 11953940561512800755716) (lf 123158724870216) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16040911047) (lf 101164465455116) (lf 16040911047) (lf 16040911047))) (node (node (lf 900803497552822404) (lf 3309923) (lf 1071975471858434118) (lf 900803497552822404)) (node (lf 131403384938639) (lf 1409068) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 10403086356) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192058031) (lf 972891878251429902) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10035389090457605750796) (lf 1179664) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 103916265447589) (lf 9371756731943835041836) (lf 103916265447589) (lf 103916265447589)) (node (lf 186922480205844) (lf 1071953478740197424) (lf 186922480205844) (lf 186922480205844)) (node (lf 16443547829) (lf 130851950936086) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615985488019) (lf 98966247473176) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 7527091336166825705524) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 972867688592605192) (lf 14967038111) (lf 14967038111)) (node (lf 70926084087873) (lf 135253084520516) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 1071975470382039088) (lf 10000375941)) (node (lf 1053937981860438154) (lf 9371720695450234617886) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 126457260597382) (lf 698136016694919176) (lf 126457260597382) (lf 126457260597382)) (node (lf 16175145189) (lf 7231871351402665394188) (lf 16175145189) (lf 16175145189))) (node (node (lf 5167489029) (lf 3277173) (lf 1062963869859545168) (lf 5167489029)) (node (lf 62125695672337) (lf 112162266251316) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510062301325) (lf 882790749182656534) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856913489) (lf 114359142055956) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 936845489248256140) (lf 7379481334988652527632) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 31339772698647) (lf 9371846803936382615596) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 1044943975603830854) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577650871) (lf 1062968269382451222) (lf 16577650871) (lf 16577650871))) (node (node (lf 1261038683667218452) (lf 8855211858086892765208) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 499765) (lf 8855355988668131672116) (lf 499765) (lf 499765)) (node (lf 123709823844560) (lf 972885280778911752) (lf 123709823844560) (lf 123709823844560)) (node (lf 3178761) (lf 15571026024) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764917767) (lf 3227975) (lf 7674737348549831868472) (lf 4764917767)) (node (lf 103915728511141) (lf 9371756724247253647390) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595147973) (lf 698139315498287116) (lf 128106595147973) (lf 128106595147973)) (node (lf 59930162339885) (lf 972886380558991372) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 17043571204107) (lf 3244417) (lf 1071984263253835880) (lf 17043571204107)) (node (lf 1080961229026328720) (lf 112163608428616) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53331750395921) (lf 15838961772) (lf 53331750395921) (lf 53331750395921)) (node (lf 111225898279995991998988336) (lf 7674674278363839266836) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3556974613) (lf 8855256889685120040976) (lf 3556974613) (lf 3556974613)) (node (lf 135801968320663) (lf 7896017207143898185774) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272217) (lf 1108016360619688046) (lf 15101272217) (lf 15101272217)) (node (lf 15638143161) (lf 96768163708966) (lf 15638143161) (lf 15638143161))) (node (node (lf 972878684850651272) (lf 7896017195049270280216) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4228243487) (lf 9371846809433940754486) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 1044953869933412360) (lf 7047258181) (lf 7047258181)) (node (lf 3277079) (lf 16375611508) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9739988966106397196292) (lf 3490135) (lf 936856483223175236) (lf 9739988966106397196292)) (node (lf 61026184060967) (lf 9371846796239801221150) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035209) (lf 1107970729880502284) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175177901) (lf 90169483231246) (lf 16175177901) (lf 16175177901))) (node (node (lf 711647915559436422) (lf 6346391609265000529936) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1482805) (lf 139654083887216) (lf 1482805) (lf 1482805)) (node (lf 132505178546321) (lf 1107975678689460260) (lf 132505178546321) (lf 132505178546321)) (node (lf 1085497268139327664) (lf 1044953870738718740) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 47830433718279) (lf 131951059927056) (lf 47830433718279) (lf 47830433718279)) (node (lf 12416639157) (lf 7527172397661583638574) (lf 12416639157) (lf 12416639157)) (node (lf 1663131) (lf 7305586267904576503816) (lf 1663131) (lf 1663131)) (node (lf 134156258083004) (lf 11812208688) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 999903581552459918) (lf 109961363914776) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806208975238779568176) (lf 7896125303430559924288) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15369543845) (lf 5534689831825006821388) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 8781532975879558823974) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 2483101701) (lf 3244337) (lf 882802292578353200) (lf 2483101701)) (node (lf 127005875364007) (lf 1294366) (lf 127005875364007) (lf 127005875364007)) (node (lf 112163609419908) (lf 131955086458956) (lf 112163609419908) (lf 112163609419908)) (node (lf 15503777959) (lf 14496661516) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3309929) (lf 1044943973791891526) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 98967723868206) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 792718756500865044) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144046262788374758) (lf 6051207677487115059220) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 97316511015053) (lf 6420241635954756255760) (lf 97316511015053) (lf 97316511015053)) (node (lf 103915996881045) (lf 7896026213243641315372) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 118759605100600) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 6789194535126662774806) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6715326495144419672198) (lf 112160387203096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564851) (lf 9371765743541136310324) (lf 1564851) (lf 1564851)) (node (lf 1585337444088922192) (lf 7305703361494888349704) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3187075) (lf 127556637229126) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 8781695110963702595632) (lf 13221666949)) (node (lf 26941055082509) (lf 7379481342685233922078) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453701) (lf 738675560167014408) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 7231916387398939181068) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787531) (lf 3187075) (lf 1062977069904658536) (lf 112709673787531)) (node (lf 106114751783085) (lf 105565330604086) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886822541) (lf 1044920335768289302) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856716849) (lf 130851816718356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 8855220860888101011472) (lf 1543675923) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 8855355984270085161004) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191327264458147414166) (lf 108862054072390) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310192311) (lf 96768029491236) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 119307280507029) (lf 7084333434206809341976) (lf 119307280507029) (lf 119307280507029)) (node (lf 1581245) (lf 131953475846196) (lf 1581245) (lf 1581245)) (node (lf 942187) (lf 9076680864566774104072) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 16510550134) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 1062968271664152632) (lf 11208302727)) (node (lf 130304812884133) (lf 100066161770526) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614601) (lf 738675560435449868) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429720636300764741676) (lf 8560226075896518934540) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 25840603750411) (lf 6346364587667236257808) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466419) (lf 131954818023496) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 1269888) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074449) (lf 7305793440084505690132) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516071190661) (lf 8855301925681393827856) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 7379517380278345973806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 78074452492296) (lf 778315) (lf 778315)) (node (lf 1108019664322756792) (lf 14496874534) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 19059081228) (lf 7084369463003828371480) (lf 19059081228) (lf 19059081228)) (node (lf 12953575599) (lf 9371864823832450269238) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 1108004264716713992) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 972885282657959972) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205143287027277830) (lf 3440987) (lf 1098997069488488516) (lf 9740205143287027277830)) (node (lf 61026049777679) (lf 9371864810638310735902) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 10403037198) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307497500845) (lf 114358739402766) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 783713206178758790) (lf 7084261372214724771856) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987412517) (lf 7527055302971760164908) (lf 64324987412517) (lf 64324987412517)) (node (lf 1080978823225868432) (lf 936839992360697894) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16443662515) (lf 118757188960276) (lf 16443662515) (lf 16443662515))) (node (node (lf 47830836371463) (lf 6346391613663047041048) (lf 47830836371463) (lf 47830836371463)) (node (lf 106115288703129) (lf 112161863598126) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810637) (lf 96766150443016) (lf 1810637) (lf 1810637)) (node (lf 115457138711704186634616894) (lf 14497022008) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1315106070263595045) (lf 8855355973274968883224) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 11806492703664571351088) (lf 123158187999296) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7047274567) (lf 6789068428839538032652) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 1044953871946678310) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p41712 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x226291fc2770431151622c91b48a87150c2b68544a27f01b489f523d8be646da91dc33d2445228641d88a10c4d38be00f801b1c5d48e6303851f085948de901804d113e48d603e87bf91061efa919c1c32463017404b43618c36018421c435f86be0e7c1b0522f805e0474816522d8f161aa2915c8070f9b22ec3e652298a6210e2913c00f0016067a912c00b0341488e30080550435488609f81af066e086c0c188090faf22ac3eb521f88f2026290ec067086d0cc6397873103450cb61988399065944be036912ea437063c2cb8540a43314bc21952178aca48561f4878aa42700bc04880110199069e7bf81b31d71068e0d38013034545ae398916aa4233f5c7aa83091d85483e1e68587231d483675c8f7f035e3c42905c4f32413154c2da52078b6211d42d95205872e1e32409c8b3102520564238814a40717fc31552018bee084a8ffc6410d4147f604f80c883ef0e741cb859303ed47ee4c3898306ce26128fcc3e506b147de0a081a0a3eb1e444c851f3907622828f8d1eb0c5d460e0128247040140be04f80f8a05b027c066502ba05a40bc356902aa217076488585788b6f0f7c8c145b58b6e15942da51ef91a220e61ca88471071232e1a088cb105322f441451ed8be610928f5c899235a10aa8f4c09f0195479e0ee80caa3cb027c07b51e3845e005a8dfc04d237d478619c821aa3bf0f7c20051dd8c1610aa8dcd1b91235476e02c842c916f22ac45b51d985d20eaa8bdc1c322f5475e1ce83a904c5475601f8162a3a718642e751d18436473e35387b68a5705242958510a39b01ec3fcc7f9239723043dc51c9913a207e45d881ea38f18a48e2c21923871a9c44c51c1917e206a8dfc42b237b01ec429c853117e1eda8ddc013002a03da8dcc4e1122d21b645e886ca36f11bc8dac035084546ce00487f7117e1e728d8c3b307f146be3fb91ad917e214a8d5c56b0aee130a8d4c05d0125469e14c86a291df23bc472818111b546962eb844b082d468e3e387faa3431bf42bc519f86061764014820290570dbc40188bf105546760a08162a33707d41f783eb0d49034e2cc83ef0f19033e067800d01a5045e26b8116a1ff0f9c87f518fa31e168a39fc5950e7e1e2a8ccc3d302e607aa8cbc63b09d21bda8cac3e323271c9c3c551918b4a463e1fd918d911a223c42141f583b207d28c5c3e30b221e2c30a83bf0afa46263ba91878c8205aa8c2c5912301460e11682bf053d46061f1878ca2ff14943d787eea2fb15fc3ba416b8ee61dd437d85ed0b9d05960b2800f02d5102e01984098bea0c6c108409b88160e5c20440998136002c04c517b80ba02628bbc03f083d1e8e3dc87a180121e8c3d051758c8e123a7adc06b1eb54586393878b0ada1c1289dc5a50f02449687688849ebb0afc89247dd917a1f727adc53b22753c1e1f6878e9cfb17a420e4e738bd618f207ec6b90bf618b2039c04900960134023810100e6043c7398e7d1e1a3da47ad8045051a03f41104f058bb2080207ec0fd031a2682739c10f020201240258047008a3d746568e731e0a3c1c146861f01fa10ec89b859707ce07d27aec10f0222012c023804522c23dac73f8f5d051a45c630f8224a2c3012c023917122c20404022861f22ea44dc30f80fd033a10ea8b8d1710096011c8bb9160a2f30d2c1135177851a187c0229175886e116c740517384b617c41075171821e01148a68f6ca2df0c94108516d86fa1d828b5c3e90f1145a63098224a2cf0bc41d551658c2210e28b1c03f02cd20b68a7882c905f22ac4175161808a45347af515f8082005a8aec4572291456e25986e909fd45668a9862aa2af08b413148a7917e229a8aacc910af1454e8a7889aa2a317dc0208420909f220c427514f91821fe28a6c53108b610d28a5c45d2293184421b51478a62116c21c480182860eaa3d6c7ad1001451600b80a983ba02a2145c28b050a0eaa89ec61f05351fd64578c848f6b1fd42d287b511211fae89e87eaa2871a1414f51418c821a7a89fc61f086d44f64638884a277186c21d51398c3e10ea89bc61f04511f1e45d87c6a26b0efc20348a591762292899c57b0985235e45d88d6a2632304425512f8c3e089a438c8c710e144b63f088869023230c4084877911e21da3d7c7af10e944ae42788830ffd44a641188bd0fc5449e42588c1113522be0ec81dd01ed1b5e45786d6918b08b414d48b18b86171434f48af918a231c45747b18f6222c2892c3bd0801448e1bf90e8a2430d8c88fc3a5054544761168268a2370e6c1515119891a15e288bc3c50d021dda88ac05b012a003407b511380c603da880c3c9220144463d887d1022d443e41f87e191861f82886c0f303ed442e0a481f4a213141c292510785720fea882c2e9220708b41e083aaa2030b841a050ff83b206340fa50fd8be6108a449c7f70d4f22fc40146a58d4a172435340fb81f6004407e48458f6a21123cfc79f1126170240cc8b31031205e4638816a1f7050400b50f983b207da87bc05b01ed43d60f690f3907a43c646387eaa1df233c3f9c88f0fe543b646388c4a1d70e641ad50e987761002873c3fb21cb2314463883ca1c70f2c1d982a707f602bc42181e30f671ecc3f347cf815e078c1ffc1170fc2230c3e743fd87fe0e241fe50e18766078286fc587079a07aa86ec48b0981436e1b583c907f9) (q (ReplayFast.packedGroup 6 0x4c823d5ce111e8e23049898f4903924c8c8e193171e863c0c04e80270936013c60a89650112020c8a28a7302fa3d143ce87ab1092216c7ee5323a62e1f367a2843f1e851e963e687a48b5f15bc2d75321804e4ac42ff92e4a63f017c463531d90d22132989d3131e9207240e5923d065a2ebc98e8f40a28b07cc2b69144a63b3aac1838f508c5f2264316c62f0b7218b298dc6d115bd4c662c981f2a62f018421a531580c24592989c03526234a04987c5e9084545160f881f3073e0e842b7814b22894c362cc81f8a5033d1c986806125014c367a3843525014c2e6758578a2430f9489053098f52202a95fc49b082d3f7620b85b9085523067ee805d257e003c0d281a107ce2304017803526154c1e36c863c9fbb230495f802f260e3d1a460c05d1fba459495f8035001e3d1c46081c3034206941f390f90b26156a7eed30900ba4afc00781a503420f9c7a38035005e3f74985cf4721f215942b784c3181a3d0c24d8e10a6133d1c95f8035005e3f74983c08912ca470e73b81071c213f7602e8fdc9fcf449c9814fe1a3864c0a7eec4351fc23f9c2258fdca573014495c53058c020862981c5d70c514b7e30b8438a57f48cc7a4524fa3ba493c92f50eba1d6100a958c49b23494a563b186fb0ec13f86222843f1fc149de0299276a4b349648ee52858bde1082940cf4b088a3d1293bd1dd0c1609d492c5237860e27528c5c59321f144363069140a20303949158218918f0a3c461c619044923067f2843f1fbd22fe30f8438917b016c21b48bb889248da3e7c3b90f9d22d630092de9167174c95848ab8c064afa44bc0472571223e3599280911b012c92d488380aa4a12440c05924ed21fe02c929490fb462c8c2487b86ce4402423c3eb22191e0e3b287828eff1d943bf477d8eca1df23c0c7650f011fa642387e88fa7211c3e9483b911e22323d5c83b0f551f0641d87c08f53220c3d4485991062162430c8b310c11f4645987d0904722f44114833918620ca3d3c8c30f4d217e461885e906b231c41a4825918e2092173c8ab05cd21a645d88688f8b23043e2479d917e1e7237cc8b50df1170644b85c08ac722042b1483790fe158a41ac87b0ac520ce43e8562872b20dc1ca4821906a0e523d3c83307290b9e41082e680131e9c00447a58f4a00223cec79d00111ea63d480088f571eac00453018c2e10ca143c053050d487e0e5921ea4bf016492f51838bba460a8eec05923b948162c892049ebb0f7c7ae514d80d645328a3c06b228d39ce3098e728297076c0a541f383b207ca0fcc1d903f107c60ec81f0a557186c955517980d245e293ec06524f91cfe1f4873ea26f01b489b51178afe445a97fc4b508414bf61d283a106b54bee0c28016a5f316ec34752f78df61d0a18ac60125ae086a136c3150755099e133839b04d94bd60a681d0a5e7116421b52f182464952977c7a111354bb604e80e4a5d7005406452e980c24b9e30b8436a5cb494421552738bde49ca882c3e522091f9e3f38395111e20da971c2f702cd4b860e4803125b1123624684c686870d0c1d551c581fa09dc8e252df84ee1ae48e352dd806a11bc9194f078b2a3c1a96dc6150c82173a96cc05f012d4b5e8e1862aa5ab003407c434d869a4b4e30e8222a5a3089c11283430515486630d9218a59f1454966c88710d7230c43552cba21e0fda964c06b22714b1e8d085790293052428852c5828a15e2961c6012505094e3228252a58317fc21552bf850e09fc92c52bd820601ea43ac56310ea22f443f52bb869644ba95cc60124b54ade2eb85fb0d7218a295ac10f00f549ae30e926aa3e71f048f98628a56747cc3e052b18d8a18a2957c1c7251914e68e780768a6714e429952ad8c2210f421b522980d648a2955c06b0a7610e2910c0552441001e00380e4a5531844953c061086d44ee2c2913aa54b1b8431e48a39182228a415c5e9236d182619c882b0c111f2645f87c8915322ec45452818486176c24f92809007200c15d52a383924a32930c5e924c14a862c885b29063231c4188394a53f0f8c203529da50e0a1a94dc42900f14a662f286410db21a0a214c7c11076216c21452978b9a1a8a94ac33724bd4a4e0e4803101254a463088465086d4a3e39b835ea51b00c404b528b8e6e150a944c42b250f03943e68856a38317143514803a382200a3eac8bf0fa94a162dc9283866e086a939c03b24e54a0631f865aa4ff04fc0c152298c221184914527d851a45a293dc345075549e613780f8a4ef0cf491c925f249f493c42c52758bca00ec22b9273897e108225ec4bd095e15e2299c5330af10a1e301842a84a70a1c12980a3046d49c639385cea4df1b64934526d88ae18f244ac8c1112a17028f0c01501a1182630491e081031904341407f80fe0004040526b869a089a934c6410d45499e36c860d0d45472e11c868290971f843f64725a396212a391c7250b7a1c8a932c609067a086a931c61108c210da930c03f24b9497e305821aa2f3184c8bc42bd87ea0af292ec46d084547460d8833723a201fa92dc2750431496642c924f0431495e01b919ca4ab072c04c525387de16640fa48a1913e18aa406c8a11019488e19b83071056488a928d13110a9493e441880aa49b16cc925c56f0981492612e84bf0199491e3e0883b10b610aa922c5cd0d51490e3159241a35a) (ReplayFast.packedGroup 6 0x511e1f59446a8bf186c219545d82a60782a2dc3a504c951661c0809aa8af1c4c3b954438172510aa2ac58f0a9216c28f7d1ef0f05514e162945187be101aa27c71f0efd51361708830a887103ca2594430949512e1da80b92893056c0f2544781de462aa22c0ef053d4fde45893f6a88721843f254418066025a43bc877119d50fe30d92a6a87b123c2bc47db8fc21f6aa1dc34b03e943a61ee837321d150e61bd809aa86f05b438c835ca86b17ac1065433968a02e460f543187ba0dec1df8404a85f002c112542d80d610d21bcc3dd06f2101208bc0b301ba0aa40f6811728571f443f854298bc64dfa8fbc1bd23ed509e2f594258066083a98ac465262920b69d683051059508e023810900ed50860d9937d0ff201fa87dc06321f5507e08a807ea83b182c10c541ba6fe043c8e6541982860bd2114c0650451505e2ec801f0f721edc8a786a71e0a080c98283b504562082a0ac01f021e47349f2407380fa01cc03f48218c02012c982821b05c20f4414188191041504e30085d90da218a2a08c101237d503e2c8878aa81b019c973540b8c1a17ac9ff540982762452a03c5f708ce4bfa461c065118550163df9403913e5006300862a901f027410b80e302f61e8213dc5d9003e180402387b90f6e453c3538f050406225c982821b05c20ed413d827d1062203c12652978b964a5a9ffc6df0c794ff601c820ea7f717d410653f988a218b29fbc60d0c7949b62f4926ca79717dc9e553b7807a4eda7f0c5e31fc14fd62cb90f8a7e704e406753f18dfe0bd29f7c03702d14fb62fb804126ad45be01e85f522dd4fae01d841ea7d3115421153e7821246fa9f2c5d926fd4f8e2fb804108494f869af807ea7bf01ec9afc7bf26bd4f762ff8449003e4f6e2ec91f2a7b3006c8df53d78c9208da9eac02100f94f4e2bc93d1828a14429e7c5d90bf61ae49b1937ea57b006c02392bca79b14c422a88bea797010421153c9803617ec08886b723e747cc03d452d8a5a149c2bc48a18f7e22829e3c7bf113e03f29e2c45325fd4f0e2fd86b723e14f062f184170402124411c902ca77f17a423492fea77b01049ac53bb807e43f297fc03b25fd4ee601091bea47f181491f53b78bd60c64108515d80da45729dac60511194eb618293aca76701ac8a453b189224ebe2f18416a72b18449ca539b8c0a006c081939aa75b178410152bf8bc64afa9d4c60327514eae37584690c794ea600d8111237d4e9e245864ca74b184431e53a385d20d72416c82d06dd4e863028218a73f0d7c19b8ac0a73b1814025810b273709fc9ccc07b239e08629cbc12d0dd60b729cac45d24394b4609380f88517082c96885c30422083c187825105160eac1a382208417095c18b820aa72709441d55391808e0a1c4298078a71f4b54049538d8da21114314538b90d2138a9c4c1c323514e1e21f9276a70b126c56b46258c4a105a9c1c05b023a027c99a5381887e47729bfc025047e08029bec02b26f70c0c101537988f200cc919528380aa4a0a9bbc531262d20de4368836a6eb17d41085373a682226a994d32901294dc617483e506b9472615d91c90c594dbe2b28540a6db170c21b536b878244729b4c0c5098906260c4814aa6cf09d455253658bd6083a9b1d14f113618a29b0c61f25e54d7e44f862ca6bb06f4048535b80ba02529acc6130bd64d5e11382250422441410753558bee08420b7c16f0f394d4e15388dea6a311dc9a7c6eb0c794d3601a846b01294d2e2fb820ea693096410753478066082a9a2c03501294d0e02f8090a683453c101533f80c24a4299ec49109fd4cee01a847101294ce622f8094a66f00b42ec8629113644c48a784170402124411c922ea5c70a4407c4fe1805a4b8c10144cb8c023f82262c4c50ad2132a53ac6a7266a497c00a8a74a4b3182c02c827724b14cd630580590d4e49e410c4229852e186411448c3852e230a7f3cfe711814cce1f3835c9cef1c2c2e747ab8f5639da998c37908013f76013849b1fb94cbe4098820a65b168c41988869fbb138c4338865226246b47ee528780a60a1c13c9286a6570ba41934f458c3a08927a1c2350b9d1eae7a280530f5610f47a4847908de3d2c8a28f42a6531564048532584f224ea927c4bf25853d169278f44a24f230424d93248c4b449c312531da63a2302993c49923494c9698e84e2a427097490953238af616b2990c17317c14c4e2be876ea6231f8487052c38bde10921a2c34503494ac602a92c2a503185c21d524f8f56118c7a44fe1a5721b447f0462fa5721b443175243a386212291bc899238746b48ee462f8d4e18ba8a2c5ff0856175c9214f0387de39d62cc90f8982b175c3154bd59132480a53ac333034927de2ea862a9183009c95847cd8da218b23d5c7ab11821f347818c1513ed296e52d8a7502e62f5252dc17902ea296a60acc1502f205d45e98e7514e544060bc842c9ea32b6c0ba8a1a9e830e5c1b147a58f4a03923e6d2811e921d5c3e64e91806a17a421047cd9e824a0498b8f490f5623047818f470f9a48f49308f51065a3aac0d792369d1f131c746c56f0b653a2e13a91008f571eac56c4e7587ce07c2738c337249d1eae7a387ab264537b602f80948f571eac01793108f5723047a393131e92072499193170f5637b47458e751ce23a348a28e8f0ea2144c748514580ae))) (q (ReplayFast.packedGroup 6 0x56a4ad6c5770ae215ac2ba930b282a4f3c02580471a7233f44618c88ab57348c9ee8ce8ab4f006cac686230aee076c2b581dd22be130c23f95a71a4656a62ff91beab4f006c9c28d330bfe0134a9e535f987a54d466493c72b3e006c0ed81dd26be3504ad28ced22be005c693803d1182329c42881550f8201caad2d415279e012c0238d4d1a025514646535faa6a332461e93c72b3e563435595a119864f1ca9a8cc9187a567c9af86ab2b1a03f6ad081db03ba457c00b803d1aae34ac65080fd0036226c44f91310f7e01ccaad81ab2ae656926abc01b1aae226c44f91310f7e569c46080732ab606acab98cba9aaf4adc98185f90bfa56146ab535f8d5656349af95a2ab4f076c0ee915f002e00f465288c1194156960ed81dd196232ec8af88c1196d568e00d8073257a01ec0d5804b009255cc659954518f9568600d823f27ca50543fd87ff008e012440f87bf057601cc13781ab2ae654c463e559fab1a1aac636959b2b3a317c00f951d0f7e227c355862caa3b547403d81ab0092567aaced59b03b607742f8915f002e319c00c803d18ae5674a8e955b0356567eab98c58ab3b1efc44f8513256e4c0c63a8c730bfa18043208c7718c21bec8e9559b83b6077463495990bfe01348af8c67004254f6a9e9302ab1b04540878c6aa78f30f4664958d278e565e0878c5aa78f54d436d86ab199215dc2b8856b0aea565cacc93c726164f3c69c53c780361aac02693dd00f64f1c679559998be31a49eec04d27b9565ea9a86db1992076c0ee915f2b2e319c6398c6900424adc026953cab2f07740ed915f0d56565c6958d390bfe5652acbc1dd03b6457c35585fb199a565600d9303113e1efcac9c07b009a333aac6ccd32a6a1b6c664845b2b195646457845b1992244cac7c109021e3152ac6c1d907520e8c0ee84370c3e0a6c07f953316f1562e09d88aeab13016445a5587813a0414943528980a64a22ac2c52f0875106e20d8016ab071b3c3165581896653caabfcc7719ee50549e7804b008e355c6849545192555f6026842caaf7076c01e8162864b0c940b455798c82474aabbc1db02c555d62f79568aae7076c0ec8531034155c62eb85d91a1a0104672556f8bfa18aaab6c20504c555ae2f784672ad312cc210556787520e8c0ee81d90c1a184c14d80feaacb184c31e55638dca18f2ab0c39d0ad61d443b9555f924e02c4598555d88b64b9aaadc049035a01daaacc09d020a02eaaabcccf08823352aaac43d0c59554e305952aa3e7013436285d3089217fc8f9555186963472aa7c43d08a2503469b554d9a6a111c6a0554b87ea2cb2aa4c4172a8f1c9403d554583ba076414b80fe903b453c40e55438696489aaa0c1db03b206ac0d981ad19ce32c41a5819eaa7f161ca7c553da56601eaa9dd531026154e628d833324ff01240d6927eaa4b07740ec9524aa6f09e408282baaa6b0e742b58774aa6754cc13c82751a0954ce2bb85710ad615d4641827722a954c60ee81d901fd54be67d8275190d54b60ed81dd002d54ae0ee81d901fe22bc1378101273154a68e7807aaa4f0f341fc5525824a03d2a91c04d0bfe175c450807aaa434d8c782551fa29e226c313551d83ba076403f9423020203dc62a41e982ea07a29f6c61f00da4fb2a8dc31b0419546605c81e28ce31a5c21b46658cca19c42e755178b2e1cdc0ce8540908320a442055158c8e15e2419c5850eca20caa74c32529d1544e33786630b9d544638787170b9d543e1f38597033a07d2a86c5830b0a301aa85c48508fa184421d550987ce06340f855078b2e063c0f955058b2e063c0fa550387ce066c0f85501a9ea53fe89685a2a9fb53d4a7dd12d0b491f4e3e98890a9f307b4a7bc7eb0b4553d61dc80af03c542362c2858714dd41ce8398dcf08864232a79c6db010153c621f844d1b5553be226844b1bd153b683b8dc108a2421aa75c5070a3153861d882a729c153a62fa8212a9cf15842498516a9cb0fb4150c72f0b2a1e2a14ec2a107420a72a71c5f30eb15386115824ca9bf1a64a6c54dda5fa0a6aa6dc59129b30fb43c654d78afa4a82a6ac5572905534e2be8774a9a3163c2d854cf87be0b5aa66c0310129532e1df8378a9930efc3ba54c78ace1502a62c3bb06fe1012a61c3db0b1a1e02a60c4ef0b6952fe1f18404a97b0f7c1628400a2470f7c89154bb8e021442a0cc703283152e6055824ea28703548a154b787021012a5ac069044152ce2f8820ca9631cc43c554af87be0b1c2035123858a448aa56c22b05560932a55c69922d552a62ab85b4a94f163c2d951f9843a47e2333c6730cce173aa52c3cf0efd4cc61ee9330a9470b3494f548f878a523a991c4ef264502f606080bca94308b416083ed053d527e3448780817b02f400b549d8ade131aa4dc4c3293317bc2115497878a52562be8772a92716442d8549190521fbaa47c57d28dd523634c83ed0536522e032829ea91318540b55487a1da1e02a42c7e910dd520e27c85b4a9030e14202547f8be20842a28c3bd057e5142a3ec5b528f713e457754798afa5152a3bc58f0a9616c2a3ac065002d51ce1c2809aa8e313fc2da546f8cee1dd2a36c319007a0842a35c67928d3031413446d78dae1e02a33c3dd06f61002a32c59321fd47be3b2871f05c247baa31c3dd06f61012a30c3d907b628faa29c3bf28a5) (q (ReplayFast.packedGroup 6 0x32ac9da8c7aaa7731846828cfd2b0e320aa8dc45d0c7939ce0ee81db073a0ea415e826322be54d437285e5087a39cc9d294e89ce71e8c6648c39073a0ea415e82632a6a1b9421e8e732a660e8c14f81dd03b6457c2f283a70eae18f4308860f2a5a0d6c10284032a362a8c54f83671541546e68e84431a3550d614d953098a3006c0108c6698730e741d482bd04c654d437287a303ba0ea41d181d901fe0a6c739847319a50af6a9a8cc92a3630e4acb87a32a6a546c61c82bd18a21b942f283a9074650d4ab2829aaa3b33342218ccea86b1e8c664953b2a6250d2628c4eb18a2547248fc91f19ce2494155895e99cf0a9c157892c923f247c673893eaa3b3324ac783a907460a7ca1ac90b22d254ca15ec39d0ad60af43b94ce7856a24d215ec1dd03b654d400b80192a3630e43d18cc907520e8c0ec951d087a11cc22e954b2a6209bc14d94350ea6339c15e80f6aaa3317c6798ceb021e31e630191be857b10f40808c79057a330a63cc07b009a34d215ec7bb103e55446398c790d7a0af2aa8c7bb103e1ee48a7823f28520aec69586bd1a61339e6328d1d1a36339c02685e32835552e098951d08e615c4a9a86e50ad616c4280551daa6a1b942f286830b9218f2a8dc5e5096611a420e4c398f4630d4a9a8c391991468e8d180ba9c5f0a7c1124c5189d622ba61ccc45189e17941d483a31c5e50d414d951d2a364edc6288513187154763729435188209dc621cc43073a0e8c62984030d7a0fd45b95435873a0e9c30994352a5a089c389803d06ee0caa717cc4f0dca30fc11f8e2f18860e741d18c5308061af4aa54e2f8eae312a3d1d5350c821b6c71787a2a9d334d42218d26a6bf007c00d8c5ea63752c434f4e2f8c1a0e742b883a30ad61a7c3b987450f151e8e0398cd482df00f4a744073aa6a0ea40ed839d03ba01cc3d1816f1aae457c131957e9aaf10f49738d57089e1124a914d57988e1104622416faa6a1e8c039843d1992076c0ee92ef0bde457c0b78c35187e312411f802527ca11143fd8c470f8e503461b9559092210720b7c39d075207740ed807325de457c13187a3087a33240ec8451089256346a08c6b1c5e3d1c699823f27ca503496f87f70ffe04d464585310f7e23dc04e8047197605bca1147a380e6076c0ee87a31aae457c977d2ef089e114469252ef9892112c6224d578f4601cc66481dd03b2355c61a8c4f187e312435c823f27ca044c3fd881f2a6e0aec61b826f027603d26abc1db03ba113c22884492b1a34946a08c6b1c5e35147a38d330d7208fc9f287fb0ffe207c3df82bb04ee33fc9e68017197600fc6a4d55b19491e8e039843d199254d43d18d49089e11246ab913d18cd355e61d8d57227a34aa6abc0fd227a1ae46748d57190d44f62f7931a9aaf08fc9f2881d2a6d30ee2bb85710ad615d49858c3b1a7135263d18cc9186a313c61f8c3b8d7217ec2ec951f27c91e8e039843d1992076c0ee915f0f4630d46278c450d7217ec2208c47189603f461b81dd03b6005c01e8c39013a457c62280270bae453461d804f027e4bbc3134d3f8172247a3d1c1dd03b6457c21e8cc9089e11246938c671a46006c0878017007a328407e8c87013a011c8a68cb72ab604fc3d140fd87520e8c0ee81d901fe44f490e4073999230f407e8d491aae006c0878d3f26be56a4039535f9a7e30f407e8cd307520e8c0ee81d908b6564421b861f053603fc09851cb808e0124646914718f901ce087801b03ba076c8af81d91a72348c95b889f0f7e01cc03d81ab00960124abd8cfd1972328c0cf81b32aa134fe07e8d492a3a30f46648d572a6a4d7c0ee81db22be548c32085f10ae20e8c69f8d350c2e173c21d869f0e721e2a69fc5d70c82043c00d85f12aba34fc36795950bf218043518cfd04de0a5c64492bd0f721eec898881f082e0aec24891caaa47349caae8d22aa3b30f466480fd1a92355c087801b03ba076c8af804d00f61efc44f951d2b0634c2a8ecc3d199203f46a48d57021e006ca914d5783ba076c8af8cc918da319c6ab951d18e546f68de957c9aaf3324a9a86b91aae5672a8ec0212b09352607e8cc9187a352435c951d18da317c639801f2b0b55746348d572b515606633957f8bde5602a8eccc91a921ae407e8c3d2a3a56b402694151985547666495852aba33626a4c0fd26be332461e95351a92006c087951d2b5a55fcac2d5a519d955fe22d8adeaa3b17fc02693dd00f633b43df889f0c524c0c2e88ce9279f119c98dc4b3083935266648c6d18be176400f8d492b32355e08088af2b1d3526664955d18e656442fd81010c524acca8e40fd999230f4a9a958d01fa31b463586d12b36567462f85d9003e54743df889f0c5217e42fe95852afd03f66648c3d279e03f46a495a681fb15dc2b581dd03b64f3c8af84c32a6a17c461e8cc92b1a4d7c07e86410d0608e46ab95a30f76207c98d8d498da21b3c6a4531b9992246c15d813504de54c26abc6231a82121498d40fd8aee15ac0ee81db279e457c2618cc9187a56349af86231aae1b4407e8d27090a126c60840fd999230f4ac693cf1aae1b4407e559faae632da6abc1dd03b6457c6a08d451a4a1ae46ab53cf999230f4ac693c72b5a330c9f293cf2b4a1ffcad087bf0da2568c6a253c7803656a29afccc9187a54d435593c72b1a567c00d935f2b4e) (ReplayFast.packedGroup 6 0x54d430385770ad601cc62284c3000a18641138c3f19920af41d481db073a0774694849b002e00cc1318cef047e2a5261fc6190c8215c41d18c3e857b181c00286192a6a19042b883a3044e0af46378c3f8db24c6a15eccc90c0e0014461807303b6077420d8c4518ce112c62a810d03b6077400b8c4518ce00c462b82bd0a2631d43aa8c6c857b00c462b8c5f073a0e9c632832706062ad4045890c800b01cc0ed81dd083633240398005057a0ea41ce8263152d0af615e88bd188a219c61f844b1a4331bc11f8cee987f311443381db03ba005c00c8031187e317c6378c7318ae178c95b889b229e056c1014c3f822608fc24d8cef19e64c74a04400580e633240028239284e30fa45ecc6b047e3d1a433c86718cd00161d483a30c0e184c0398225053e07740ec80f703b600140458016800b54d403986070c26179411283a907460a7c45e81dd03b203dc0808c450c7a1aac6688c5b199e333424d8004989f337c1fa8cca917b119445e46079a42181c61a4c3f987e316a303c073188a181a61bc4592819181e664807319a2181c1ce83a904c630dc2bb856b0986316c6668cd50896313a698c5770ae215ac2ba8c69047e4c2a61bcc371a430ea43038cd100e63324a9a83a30532348469895331fba461c8d593e50ffe213c62288c12a5d46ae64782751a05461e671827519013f7632092669a630e8c1d48299155134861d183a9053233246308c5518a709d45544c4f822654b46249385199931364b180b9124d31260458c47922a02e44844c45806a54b261fc23f198530dea9a839d0752181c13180730bca559c94c86d9235611c431e4c3587520e8ca1a4867847e33a2303c1dd03b601cc20dc033002d0af6019952c80e733241d483a303ba076415e841b189256343038d4500e60a6c67f80ff04ee219609a893a80e7332415e80732a363134309860707520e8c112958b053d181e43295350c82332403982bd2a36313436c860d0d46106c6248d33009a181c1d483a310ce0a64aa98cfe90cf54d46648073057a546c62686410bca563a432c2bd2a36106c6248cc900e6348462644e38c1646fa20dc4e30836181e0ed81dd26be457c628441b89c6546c20d8c69088e332415e958d2a6a0e742b591bf0bf2180c3038c73230e31da20dc4e3083612446648073057a546c626953509362194691844710ce4a6461b4867999201cc15e951b189a106c24d886510ce138c69184472a6a30d436c8c37a75234aa61ac39d0752098c15e951b03b6077460c801708fa00f41028ca1177e15640a98a0690cf33243698d3090cb138c00d8cc9057a563420d849100e6546c62695350752076c1ce81dd22be098c94c886528661afc2688cf31a720134abe486583ba076c8af85770ae215ac2ba88652af64c2a432c447017218ec59944e38836076c0ee8c35093631148af9583187d106ea9a8cc900e60af4a8d8c4d0aee076c2b581dd083630d4ac28c3f22be130c6228c3710c9001621f802709c63f7443380050f8a02ea61bc6d9183e1b4c6294865988e10fc013811303ba076462786bf0c06561ca048c3710ce219407f9131114e09bc97c8416ab0b106cac1c39d075207ec1318c35199255ee11f8a968837332403982bd2a36313420d8d21aac2553220dccc9057a5634039951b189a106c634804d03b607746908c5f22be3144633807b0f7244c4abd4d21809a54d42f28cc9003e01ec3db87bb235a21a4a048c730c82563c8ee8c6088370af46909583073a0ea40fd826303b6077454a8a93083646aaac1ccc9057a01cca8d8c4d2a6a15dc2b8856b0aea560c985804d003656342f293a900f633cc3db8641235a5642ac1c1dd03b6457c2bb82bd0ad6130c57154098d7e138a690cd210f6e46b43dc8cc9047e006c15e958d2a6a01cca8d8c4d0bca5024ac193a92b0a33cc3209591ab1e4774671558f873a15ac62091d2ab0b4ea48988239003615dc0ed856b03ba457c26192991a5655eeabd8416ab0744c411f823903b60774675915f1a46105c2ef8d3b02de328c0569584a813332415e958d2a3615dc0ed856b03ba0134675915f09865022690ccc9047e0af4ac680732a363134690804d0096012467e8ceb197254b48bc803d1a3a328c0d9807e9a43332400d82bd2b1a01ea654ccf31a424edc6554c4d83b607746378c4d1a8634dc00d958d088e0134ac1823f19de02b400b803d195256143dc807aab0b05443d0558398de31346a18d372b1a560c223857703b615ac0ee958519de457c261847f1662005c01e82051952056c5d65585ab060134223801b03ba07649d4807b2836354c3dc85b90f8a5564647952b01fe0a5c6815583809a111c00d81db03ba126c694915f19de55f6a0d957b8b7246faa8dc0732a363352ab2c70b0e09552e693844d1a81546e8a4846119a54ed62f283a70aea19042e787530e9a1c12625c07b239e48fa621ccff089a33ea29cc04b0a7248fa620c70b0ee530e6098890a857b01cc15e8cd48f47119c20e42bd8f463324a9a85e50dca0af461c863d08e6312a61ccc4f07520e8c3098c41053609dc625875718850af66648c3907521e8c1d1829f057a184c739d53315510af67398cc91872563c1d487a307460a7c0ee81db073a0af4131915f18a254d437285e52a360894a998017040a00f4a9d804b153e01ec3db815b0d4e)))) (q (q (ReplayFast.packedGroup 6 0x32ec4408d4699df32d491c8d1898d70014032804504de03b46358d3719fa33bc9824c6b800a01140398c6b18de340c00d860b273131ae002804500e631ac677930519f21b4448d4cef800a0114039880b0f7e01ec00d8c5a98d731ac67f801b2a524c12627d54f1a86112469940e3800a01bc07180ed189d31de66b87cd003631dc6a58d03197e22046aa4c7788924f7a3e6cc6f18b2318463b84491101038e0378cd70db601c40ec951a80df219c002804500e6335c071806f1a6e343c6448c69013a315495e87b70f7e1a9c3e4889f257233f4072826f04f234e430c92690db61f32658c16b0ae20e8c3c547cd9a1e1f346994c5588a234cc21e844f2b82348a037c005008a01cc03784490bfe4f642ff844918aa491cae14c5f8bae105a037c005008a002c0398cd71a2a31bc647801b1a9601ec3db86a700de32fc0348d031873182c446406f99ae34546478c6f000a002c6a595871aa619040398045003601ec3db91ad01c617c4433807102da48e40378d550c32474c61c826f0e4e1aa261cccd70016352c022801b00f61edc3e492ec81c7219c002804500e6335c1d483a303b2475c9af8c3b00f61ee43db914f235a4c7461c826f05320a7c03480e31a2a33bc6378c8f197e506c11f809d0f4216e4508817d0859038e0398005008a4d7c03d87b70f9246b48eb85ff085a4ee46408c5f19620274071817d0f394ee60398005008a01ec3db91ad0bfe10b43e487b9277232146318cb5013a1e840be80e2a7734f742ff8cd7282a1b449dc958118d54c7669b8d0f1a623c146754c3ba3ae00140059433187611246a5cd29088e350a61dcd3718d211442278d331a4655fc61d4c39a6be475c4338005001601cc0388cd72b7a30e49cd931d1a5234c454b4d298892110c6a5956b1a514c76039886726be30e49cd91d726395546640828719e54c769af8a971552554411f82ab26394e6ea198d0f1a2a345c2fd91be987301c443395bd26be475c002804500e6335c32086db2afe30e4a198d151a1a01ec2eb87b92262105c35184910b8653ca61cc0712b7a335c36d80731872475c039807102623482433c073000a01c403388672b7d348648482ab1235219e002806d27360e8c03383a9053201140058cd72b8e57144338d0319c633e46308d2119f55716229957490cf001402288671a2e354c6798c731a563486227941490cf4d7c8eb8005008a01ccae6880b0f7e01ecae2827f151a573c433844f1a41573e68a844f1a195736302923f0432572e13f8c84ab93340c68292b719f5571e32086170db61a8aae2cc8f089e321aae1d2bd18b54e6e002806700e601c4ae18d15273656fe09a8916a737318c0028067190a01b467c804500e2335cae2939b2b7e345aae2c43d089e570468655c3800a0e8c03383a900da0a6403980712b7e54cc61c55c189664542adfc3a3000a019c1d4806d0532335c32086170d461b6cadec135189d56ce67f8275191554eea9d8cf8a91700e4ad9526b87520e8c1a6948b24d5001e0038182ab7703fc09955b9807e55daadbc6b7183156d63738613057956ce2f88261041d56c625c91e6ab5f04740918004ab5b00cc8b955a78dce179434153a58dce17949d255a5873a15ac34185ed0ee5568e2b8816d0aea151c1d183a9053232146878cf91a2e346413f851f170d568630a86a2aafb15dc2b584c3000a01840398d1118c63434abe8d0eab3b09bc3538218ab3709d40d883372846473c10b534f8bd64d3aaccc6eb025e13faacbc7f9233d1e8e2f987a2ab2b00ec25a91e6ab230ea41ce81dd0196033c01c8264ab1f110c215558d805e0252ac5c1db03ba01b400b51cd8bc600b48e68200ab0b0a4407d5583836201faabec49b087e25ac0428c0caaf71f24353821701c605ec3ce55698aaa152c219556788a218049ed55578b1a07b2a98c0672a61553e223954eaaa7002c07f553d8ba618a2a9ad2ef2a7a3492a97cd111a8a48fc67f5525a1e60fe2a8dc13b01f550d627b80faa86734542248d0ea813113c693517180da45c29e4c83f07ed4e1622885d92791334ea99893a989f01cc1ce83a30ad63324203891119a6313c9b1c7550ee54c76acc8c6ea6374f9440ec81d057522ce95988b2a60f111c9d4480384ee200c91f52f98bca3a2e30693069ce7125c41a4c49893e556215ec5e50c7901ce0028cc918b604140878c7f00b630f2002d53500e6001420d82bc987f00b42f18c3f285131166938d4b088234d245ec0511d15106e2f7803508d655a215ec39d075201cca96803304c6106c15e8005199222f462d8ccd047e4f943fd881f19a611d4549955725ce03f466c8c7f0d7254da45ec0331985181eaab8ccc8837335415ec00500e63324a9a83a90746179437284770c7a1834309829b2a4a39ca002c07303b6077420d82bd18d6332430380051186322c0828073188a34942bb856b09860ea41ce8263117a54b454a8c4924cf103c5494c3fa256105a338d3e50bb24d8a15ec073188a30fc33882bd224f11142258d22857b07740ed8017199230fc36885770ad601cc62284c3057a044c1d4839d0066098c89392668ce3332461f86070aee15ac0398c450986001430c8225057a044c1d481db073a077400b803304c619c493388c110a21eb49f28cc2a4cf00cc4338c49152519c6368843d089619c44338a9a987f) (q (ReplayFast.packedGroup 6 0x22ac01c803719ae0d5c6748ca1190e1764023807b0f721efc8a7889f040618a418485fd0bf634b469786fb1a550d5e368800b115600e401b84cd00e2335c1ab91a5092204e4067823918961ee43df914f113e3c1495b9303193617f42898c30989701ec0238c7e86af076442891310f82226c03d807f2606011c02481ab0bfa31f46498357244d30ee0ab8202986333cc67b8cf50df7190437d85ed23a522ae0ec8101022a042c8f28c848feb219c00588ab0202045408587f49157219c005862f01c622ac03d807f009601240d58cb32ae63402455c06f10ce00e401b803b0c5e038c05587bf113e22ac61d804b186130ee3df889f19ae33e467d95c9193a1b4432086170a264c0c68385fd0bda342437d85ce986317643dc914f04063c141da87bf113e1edc35394132ace4c1461886b7045609ec41048ab99d2339467185d70da2180431448678c5e038c0378cd703b60774ac58867092212fc61d88ab18b601ec3dc87b722621a9c62791a519f6225c00b80671895316e0ed81dd008a005a455c06f0c5e219c61d80e32b16316c4554c3b99ae07740808115019230ec8958c4e98b7335c25f84910f721efc898889f189e4694a098cfa90cf038cac5862f00de077406891e7047204044338f050ffe1efc455c07b0096331a433d1e70202335c0ee80d104c2562c6728ce30da2012c300807b0f6e1efc353889f112e4c1498188aa8c5f038c0378cd703ba0064010801f10ce562c08a86d10f5a12fc068823904c2338c31791c91157312c13795308f5b522c67440e380de335c07188ab0f5a0064010801f18b612fc6664c5b83ba034413092c319d11eb666b81dd18b631846328101019656c40648c750472098442887ad1e8d31966308c5b2b52319263ac49118be3152632ccd703ba34cc25c95b102420344644823904c2011c675807b0ff23c12630cc5b022a31843dc959298c3045466b85770ae215ac2ba81dd2262453c6308ccd234a1244068823904c23c14ad4930a98c3493c66b4c5b99ae1904005803b006e00e46328c5b0922030c630913118be348c62a8ce918d7045436893dc98cb00e401b800b04720304630914f1e0a330a630cc6103b607643dc885500f601f408481ab199e17fc216851b115e068463d81ad18f931860ee81d9009a012c0238cfd19120a5c07a4c5b807200dc01d81d9019e040462d87b900f601fc026804b009206ac6918ca319d633f465c85d72842550c68e4c5b99ae453c62d8ca12b5633a435585d904061a0c18485ed1a59316e2eb95a9194633aca1085131a3a34ec3aa8d349157335c0ee8d0f009a22ac433807b0f721efc898914f113e30ec62780d12ae2480a627c491097212fc68891a51a1930ee66b823904c23c14672486783ba219a455c04d19ae077408088ab0032008406584bf1a1922ae0808cd703ba22ac06595b10192124425f8d110472098468691a519ca21443d6c7ad1e0922ae08085ff0072339461d803b1a1a55c42ff849125ca105a071c06f00e2335c07181011156343c68b804d18b600646274c5b9a2e077406595b1019212fc688847f0cf256da627c5ff19ae00e4ab88ce52786344425c8c3b819e08e462748ab8202335c2bb85710ad615d40848115115630ec8aa8d452b62002c4574c4f9e0a46bc2154c3b8bfe335c35c8c3b18aa479c0678019007600e411c8ce90bb2548261dc5ff009a47ac95b48ab99ae34e469984b92b62565406780190072348c11c8ceb256e454c78240e380de076c0ec80e31156313cad48d390bf61ae461d92b7113e1efc03d807f008a01240d58cb9033e0d2c68e81b324ae328a61dccd703b60774691803b002e30ec02293da98b309847a34c55897212fc6924c4f99ae076c0ee80190006008400f8c4f18764a1ca3a8c4a987715dc2b8856b0aea07749858c3b1a45313e0ee8d2b187633ca625c1dd190e30ec64048ab80de335c0ee939b10cf006462547cd824222ba071c06f19ae0774071804b0c021f346878d171156321443391bf1897008400f8d0d19ca30ee25f888184c20342433c04b00160064a9547cd81c63364300804b2389038e0378cd719f233f468286b927ba522c671406f99ae0014039800b008a219c037806501c622043e68cf918c233f4682801b275201ec67f87bf113e5724ab58d008f9b0014037806501c6335c43388811876018c02280730c02312c00d8c6318d231643e68c732b1247442ea8c650e9231d2625c601000a0114039807b0f6e1a9c9828c4b04ee46fc6874c4b8c0201cc8df8d389877001402280731a2a31bc6818d530036312a440c005001630ec4408d4b1a6d22062248c5481c7219c002800b19ae313c0718c3b1a52315469b40e380de038c66b8641000a018c0328867008a01cc4408c5b18d233f465c801b00f61edc3539305247609bcad08d3c98b701cc002804510ce01bc032806319ae19040718881278e316a440cd3718de340c65f801b0c16220403d8d550f6e5674ad04c4f81c6335c320800500de018c0328867189e31ac63b8d371a0632fc44095a11aa931de433806f189e0014022800b00e631dc40587bf00f601fc00d801d035655dc62b4c7790ce01bc0718c4f18d6335c320800500c60194ad08c7719fa32e491d8d3c98ef0014037806300ca011400580730f9a31dc00d807b0f6e46b467786d119fe) (ReplayFast.packedGroup 6 0x4c923e6c00500e2019cade442b80de10ac00d801d0f9a314462b926118d91f36215801f1986522c66b47bd803e00840ee835718a233a425c888088570134071806f19ae07743de87f508560d5c25c95b102420344080823904c201ec3db91ad2aa2473464382871a5510ae3fa87bd009a33240718cd7111a522c3e6886700f61edc8d69551009a01ec3dc913119ae07748df842b0c0608e40688491097e4ebc69547cd83b201948f281010f9922361d483a303b20a6c44b888d282203ea446c897237e219e08a8c3a8feb01bc3068cd70db219043de804d01c617941d483a30fea219c080807b0f6e1a9c351826f283a22348e98298915733348e68cc2911b0a5c663486783ba032c34080c88feb183436c86410fe91ef666b806f0f5a0134039807b0f7a20bc3db91ad0d4e1ee40028cc901c6335c03785e50aee0ea42b883a30ad615d4433829f111a184c03491bf0b72180c63991551982506c04e95510f42084409f822305ee32a419981b106dd219e039800500ca219a44bc6030c163412446c4272a7654cca0e486789c646fc3018d048feb1a7c2b883a323251bee66b81dd01960324248823904c233942f185fd882e44ac100435788d255d2071ccc9001601bc1d483a306ae184c2fe80e31c5d1a8637d81b3246a1ffa215c7b90f6e453c8d6842b0b72180c1008cf281c701bc07185fd0d42002c00c88af0202333c3e6cc7919b11a86005800500765584a7445fd80de0d5c3098cd70db217f21abc35701c6335c03787ad0016001401d8cfb19fa110c00c8d05186a180c9f38c8286af038c0058005007601bc66b821500961f34a7483570d4230d4a9987f50f6e1a9c91f82190c1634e23fac01900f6042464646a18dca1a821abc00b000a00ec07187cd29d2335c03785e500e20d5c23e8e8a8f9b558403747ad8db21a8630685fd8c820e742b58cb10d3d0d5e10a8019001630d41ab8c8924b232421abc04b021201ec3db86a7235a48fc8ee8d3884f709ec221844d1a6509ee69184471a49038e005800500de335c071814f24c6184401d8d270076552c02580390032335c1ab87b90f6e44c4353923f1a82045413d841719da353424891cd04724a6213dc03919ae16e42f1821919e609bc13d435786ae01ea13dc39d0ad6190436c8cb10d41038e037800b229601bc13d80e306af04546a040e380de002c002803901c6331c13d803b06ae17f46938ced1a3e178ca1046fb8bc64df2317c15b02aa238a2fec5750016184466b857122f24ed4935854122710d5e0058005006e325a03fc8510f8201fa13dc00b24c5053e30886e508ba0af207ec7f70faa060a071c00b255a01be0388cd707520e8c03780e3087a49ccae78cd50892114422792ef28123154691827b0016006401b80391aae32846748d2b01fa0a7c2ec8c87008e04241ab80770a721ee43db8cfb229e1f5430f88bf226e080c8a3851b0666053c0c18cb686af06ac0d6959e84f7335c0ee958b2b62034467d8121047209843008c8719d2223400f88931e09038e66a806f19ae0774071835704f60064010801f18aa1eb4068889718b109ee1ab80e300de335c317827b0bfa1f3413d84272b1600eca918d248bfb01bc07183570c5e09ec37d958b007600dc01c8d0d1a561ae42fe8101021222bc64346fb80de038c1ab862f04f6335c0ed81dd0df6457c44b8f471a8a344467f85d910cd1bee6868cfb0fea012c6868c8702121bec03d48978bde4f1237dcd0d2a6622aa13dccd718aa02ac0ee800b008a01b403380d123ce225c13081012b8a33a403d8c3319f609ec643462f86ae038c0378cd707520e8c0ee840d0df618bc005804500ce0a6444b84b92b8e56c406881010472098403d91cd19ca461c45548979a22225c67f462f8df60d5c071806f19ae18bc3e6c7cd19fe012c62547cd87520e8cae387cd0531312e6278601189654ac44bcc8b021254a444b4c4b99ae0ea41d18c4a989f335c1d483a319f2344402586011897571ca9582988c5f1bec2eb840d06ae038c03783a907460a6c3178cf91a22345c689845b01fa572c552462f8fea54cc3178047115630c6084807a91571edc3df86a7113e4c14ae4462f990618bc433c04b11691fd603880d5115e18bc08081210bf61ae467f804b2a691bee1ab80e300de01b4ac580371156040466481090df622bc63d46fb98620404ac580390c3e01b42eb810910ce226c44f914f0f7e1bec03e88af0fe930c603695451862344461dc109191530c6aae8c8d0212344a455c06f01c6562c01c803700da175c1ab8cd7186222ac64f8c9b194a4adc25c8cab0c82551436d8c7b008e473411c95a49157038cac5806f006e00e42eb8c3100da0d5c0388cd711561ee4898914f18ea144c61d954518963d1c782823927e5312e66b955d19da353c78285ed047253ca61dc06d07520e8c61d829f22e130ee06a862f256e1f3468848abab1600dc01c85d71862187c036807b008e1fd4aa288678c5e4adc66447f5808e472c645462f8aee15c42b5857522aa1f346a2435781c601bc3178867001600ec01b80390fea22ac66486d106ae55142fe85d70c5a30c6005889b113e453c3df807b00fe01240d586fb192a55cc65346fb987655022fec1d919d232842ec8d2b0bf618a444d889f229e1efc8cf807f2ab6346c0d59543196d0d5e368800b0076))) (q (ReplayFast.packedGroup 6 0x1acc30182790c7e1a3a423c1d9108d19fe2f9867e990f01049a54c85877e534a641c4711d2122fe03688be990301049004c7f87c6460496d878a98f70f6c87890ed18f531f61f0950498f716343bf81eb0e3205b42a04c7789aa169263ad2cb2a3131ce8a8927304c51dfe1ed877e98db1624a274c698b224852632c3b105660fda630c58d21e243b40f5833b0efd316e3ca85850b453166398835c98af160c2d14c558d32034a629d17f03d504660f6942b023131462c5817503d5313e15b87ce98970b2c20345b78b0e1d943c885a52276221434290f10b6e03540f64c458b46310e892877e987716641f7878a986b06341f3835898671c4c3b84919877e0f84a4048af85360a7c04f9474912f0f04a2d8328911b1cbc3ae48818d0245f2433c0b103c5203e1f686990f11200e39692708feb0fbc2cc80d30f161a5493844bb87de4c32256c4ad097615e23e6c01f0bb222ea3d6c03723c24fba3d5c04b26091bee8a78fe08cff00fc212466d88e24aa2303c05d028206f40d245778612080a2b8c5ef279d10ae02c93c284f71dec57840e38d3e1cbca2f4087866e0c52039c06301fd01be0378c3d00e6021c02d95ae810f0e8c1d4842b1102017c14c8d13191a314c6804073912e54b4071843d112e10ac66b85710aea018402f808700b6017429f827b00e6203c8f388af097e181c3d5427b87460ea414c81d91216237447a891902ea19b465a40e38856344c21580e3000a01cc1d1805f0752016c14c890b04f6018466b91ab0aee244a336ccb304ea31f22bbcc450836200c2228d3484f7038c0028cd70f5a15dc1d1805f0752016c14c827b19f115de002805b0746017c1d4829900e6334a071c8970856335c2b8857503ba1f3406488af24e608e4071952d008a018402f805b00ba14fc3d58607188a183430785772b4632f2303c1dd019208e48f3849119ae22bc37d85fd1119038e66b889724e6181c07180948bfb178c2fe40e3912e479c66b81dd019219b411c88af01c61f34215804500c2017c02d8c450fea15dc37d4607912e479c66b81dd019219fc433442b8856181c0308881912e54b2433c0e30c79181e0378c3d112e54b430388971102219c66b805f00b630cc61a8cfd1a66322495c82750da204344038ad9103e449c15d85ef24e608e41078d30986b219c440860715b2335c22084451a4a17bc8db4c339a1e3444455c44515b1181e44b88672ac2335c1d483a308361f34002805f00b60a644558607199122ae02d8c7e8c0f017c3039367198d2206ab08cd490cf55840ed81dd087a219c215846f08ea225c4408d151a6e005c02f805b1a0649dc6474897801600bc002488199ae0ea41d18897110222bc002805f00b60a6445548af83ba22ba455ccd703ba22ac457c261019122ae00280732afa016c48d890b0da2200a44bc3a90746225c00280732afa475c042805f00b6348414c890a912f10f466b83a90ae20e8c2ba81dd110203240658239092219b437d952d008a017c02d805d0aee0a64ad085470f5617642fe888d9a4633ec93b8c868bfb00b42fe46fb99ca343401686fa91030214a96486780de30f4433800500e6021448b486799ae076c0ee802f01c621960428016900756cc68845778aee335c0ee80c904c2200a2bbc5770ae215ac2ba8d051a56351469c938722a9200ea9983a907460a6c49d880310ca0d5c3fb86a7247e54bc0868c8290cb34940868c8690073d1c0868c808f9b04acad8442b80de30f21abc02d0bc6080213dcd1700b6321413f8aa881c707740648679019501be66b806f01c610ac21e87cd06ae1b94a4c827a86af335c215806f06ae184c21e82bc86af335c037842b087a17947458cd701c610ac3e6806f06ae219c664880304ee2192433ccfd0886111c67d956b19fd0d5ea7483572a99219666b80e308561f3440183a907460a6c21e8cc900de01c4432827b24e649840028073008a24ec09a80631102202c3df88670036007462b4881a47e54bc2238cfc90cf219c2238ca32ab632e2433cd491975219666b80e308561f3403783572a39203e08095b100e5200e69c8443088e34ac6a2956b1a991f3666480e300de01c466b83a90746562c407800500e6019c14c88032a661f34432480f81c6076c0ee880f00ce005a407ccd701c6562c03783a907460a64401842b087a01bc9d980e32b163324a9983a307520a64215843d19ae49cc1d387cd1886552c90c836319a2113465b8d2f067a2d8a3e6c42b087a335c03786110f7b1794ab1442b9992038c66b806f0752076c1d181dd0f9a1b941ab87bd0856562c22e93950532571ca998b7b002e0114035880f097256c4068810104720984455480faa6601cc03d87b90f6e1a9c3e4880f2b9a1af4685480f8aee15c42b5857518e634148aa880f19811f363e6842b8856333a3fac3a90746469a3e6c0e303ba076c00b87cd00de335c93a80e32b1633241d483a3008a019c14c880329161fd2401c61124dd1fd643388030fea3494a9780212a51200e0ee8cf31a56007c8e6807b04721ee4068913127611fd60ee86bf0fea08e40688491100648fc9c588069007338c67d801f2a8e4eba3fac80319c6473467d47cd8f9a3324215800500e6011466b806f00e231a400d807b0f6e1a9c3fa806519fa48fc3d68d388feb01cc1d483a3191204d43d68d39053e) (q (ReplayFast.packedGroup 6 0x922975c03725d64fba61ac3b5186952b63a487709aaf52b46ab9518a61301649848c9ca1d70f7439890eaa7af4f1c3f1429385264f5a8f7c3d10d1216248f74c358fbe1f94418881307260be412448cb87aa1c7c4658c6c844b54240c68225186954ce13185f12a6554f610e8298aa770bbc1d555358bd60842142c28525f954ce0198210aa6343c48769155074a44e2a97c737032a4a3c8b892e4908321ec42083f6aa5b0edc0ad81e0aa570f241fc513987b644e267dc3d319f554a6020935486171f8c411830aa92306042c58341292207aaa91c2c723bd44a6894830c8123003c0098090aa3b09a4132803926e9546e01c8037064d53a61f5949ea9c3212c65054d387be527aa58c3df058e44d2a4fc3c3296d52761ef8cb484970ec41254d038d36340aa44c00b02c552061e193b50eed17d68ce85f4a8eb0cac01e8328a3cb0a7c14d806523c951ae008800b019951769da877098c30f5463087dea8b716341ed81eaa89f0f6c630543787b6555a43cc7e910f150ce2ac8484a85701a4151542187be5312a0ec42f0905504e1e483f6a8231a1406a829c8beb0c9c2fa820ea8131c7c3c1419b8336065c00b53fda7e601a414c53f3853e0a6430c8226a7d3002c07c53db8afe1dca9ebc0a327ad4c2e2bf917d0cd24c2a9ecc7e129e94f3e1d883faa79b1fbc9e3c7dd036d48e61f39238a78b439463653c38bea4ff419351558b1a0f6c87890ed22a94ee61f494b08beb0c9c2fa832aa76b0ca42f88d2ea76300c40b153ab8afe4eaa9d7c3cf07f54eae33a8776a7530ee405782a904564e6ea7a93939aae09320cfc063033d4e362ac863b0ec54e2e24c8c9e85070f643448282a70f165c0ce81f88f671ecc467537d9aae0922112c22506b94d9e2f685e70dd94d7e34a8788a69708ac3f34d198fbe0f648788d18a69305b40db5333a21e0fe2629c5070fb7162c62941bb8fb606ea08cc3d302314c961d9931d82aa07828fcc05b00be0a620c8c19123f14c361d2831304c94c2e61d948901a54c160aa94eaa6070f8420252fb87821c5c33e8770a5df19dc37752ed8162077a386c50b0e521c3469852e58aa2150a96dc4411b854b0e1748358a57f07d403190f8a55b43b46364f579eae39ec13f8f72a53b00bc04942258c3a0892943c8c918d9457e2c583db18da06048af50ef87ae43ba93ac8250fbd49c62a89222a4db0ba4398835aa4d71444a8a526380ba069292dc05f1e89495e14f82990c32493e02f8226a49340dc81986ad206943be3448d1921de530a3ecc8250fb133ae3988c3a8ce719cc67552398e6e06741ae52358b1a4662911d2d3226e08840348542a42b0f241b583f8a4070bac19452018afe47de1e19456a3d71c643bf517f816245fa8f3c3c3234d198633b8c328cbb1a947e945bb8cc216ec32e51e18c2a1d0a8ebc71307861dcc2b294d907da1e2c34d8c330cfa200a8e8c731242e1dca8e5c8030f15472633c8266a38b353443351c1874209aa8d5c3b3056631d28d3c67522f946961d98866a327159c29f41c5838a07d28c3d12f0a8545fe269840f0949457e87781eaa2ab1dfca1b81eaa2a715640e951458fc20acc89d514383f60cb289dc83f07f544e6a6191432aad44ae1f6859901a60a4487c51278aca52726a4c2c31a9108960328224a22308c41d547158782081c38a83289a33163468c510383164bea7f3c05b012939d61f780d51ce91fc688887f09fc3075c9ad81d09e0f0f5c0f64e9183b60bac881454f8a9e075269bc0f31a6d3a2e102815f065938bea708d5790261f926aac20523d11fd606986910fe9354e2cc90fe9a9f0fa4174863b1a5a45ac3988d270d22474c1ad4d4da21e0fea6a5d0f307f53526407872d0d3245ac1f6822d1a45351e32082649a8b170c8e04d4382f206da6a0c6191a7b01a41124d3b81ee0a8a69cc3a507360ca269bc0f1002d34d60fa910b034934ce2ac87629a630bb438248bb803a06cc45d4d2f86520cac01e820e9a5b0bb438691609a571cbc7834d2985d6005a693c7150eb5348e14d8d23053d349601c93649a4701941134d21a21e0ff268fc63b0de934760888e149a370bb41d54d1981ba07b268bc8a50ff534560fa90f900c603e2689d0f307ed0c3e1e0830f2725344601d84249a1f00540d24d0d8a023ed2685c05f0441342616c8f7683ff224c0ff4d07987656840694d05861e0eaa3c7c59907de1e3a681c69d0b9d34063f0886699ff08c43264cfd80724d2267dc1810b1607aa67cc5cf19ef33d410f835a99eb1cac39a85ce99e70b7c1954cef8506205c41e4ced85d24cca675c3c10586081c11682648d271a4c34b85ce822f0f5c08b4ce98eca44ea215c4450855339e025959a99cb1804a9e4ce380a64a72669c445278533462ff938c998f112c7f344cb8896132a660c441228932fe1ec949e997b0f846254cbb8b0644222f0c5d52add15de2f0857699730ab46734cb7809a563a65ac3bf290107a62c581e899670074aad4cb1876e5172655c2cf28d532a62f493aa994f009495f4345828e0d12652c03b24911d9e028925a8df31d9c37c4ca3835e488a650c3b92a311dfe2c6877e98db0f546364c33878630ca64fc02d275d327602c941c993701acab94c95877e52fa649c61124d9324602e91f6991f15f4a494c8d807e4fa2645c06b279932261f0918a8d1f) (ReplayFast.packedGroup 6 0x1c2420785bf0cbe08e412393971cad3ce601084432556038c7f58f390d5e59f4868882d06663cea79ccf39219606c44168333066e44bc8014dafa0be413c8318daf0d5e110c83080e320b15a1e6198abc95bb18e49544ad7ad0618e456687ad0bca18e43a2874b197a55143b78a9315ae15f432a8add0f2e43226a6cd4d21c11eb62f485e50c6e18e43a587ac9e77426c955912f1e760cdc8024abb8b0a57c4a5247ad986632f4aa28adf15762a6c573815b0172103c77187ad1c9d5a163ca8bc6ad0717943a296729fd73fa47f686af1fd55a06b408967099e25bab40c4dd09ae3042a66d5b329995636064958c98871614621496389b613844b1567f825e026aa44c013291159e6b3c8adeacfb110c0d8909b25563ceab3dc3bb2c621012b3cc9a500ea246ab3bc1df2ceb44b42d05673877e1dc2966c58329d64b342d0567182e60f4cafd566f870a4e32b36ccb110963142465c2e1119559ae15a93ceacd30efc8d3566787da1e22b32c6110865598e33493a6acc30edc0f0565f80ca45a2ad7c3d9188949b61bb926ca5df0b349774d4f86ee353a65ec3c52b5d15de01485768a1f0ef465e42f385e6143ab2ec3a900de193c1ce8268acb7007c7a3524780b2491a2dbc3db0b6d29d60318a74a78300b49e0557b809e55ea63ac3b918e959661ea8b5cac8b0eccb2254878b0a521c2d156578a6210e2b2acad5157e457c50c5653879e0f2c1e48b68a15342a483f844d1bb959461dc81e2ac9f16142c38a24ac9b0e5c1ae564b94b231b453756498022002c068564799422c62b22d33303c506260ae8188ac8716142c38583151159062c28587120d58fe1e68c50a3630f348d8493d927a23e2b1ecb5d16ea457c5b84f0781ba3c1ab10c7650f4d10e603584388193004400580c8ac0b57fc2d255bf8b0e1f7c3f090f1110e07b408685a49abf56fcb028d5f021e37aaaf7d5ef2051344625f8d10abdf57bc74b5079a0f25882b1dc585232158e61d99190ac4336dcb108dd6ac6f0ee40f055f1abe2233a621cc430b49521ea438884ac6b0aa45975633855a0acc5835631873e0e5c194562f828a058a6aac3c104ca3554134562d8ab2120ab15c3cf19d1477e1dd91de8147028c1d55629874a0ba469156279386438c4d856258076108ab11c0ab2c3f0ecc0f15079ac3e41e42219092ac4311046e2561f8892113c833561d92e2133c4b441898a1a0622af6d5ed2bca244ab0dd151083a45dc2f9832cabef57dc4ad5619925e25041538960ac2f0f5c5b4530d87824c32afcc3c32a221dda622c58518893476afc8d1c898315fc260561582da57eab09cd871f563e6c9ee8f46ac23299cb07cca11459030e061801683130bac0c4493d926633ec49e560d89ae2fb2b05c7e11941582684590a308923732b03c5ef083934462f78d10ac0b04240828d5aabfb57f4b028e1d0206361ab02c1070216356ab01c0612c0300cc04a55ff8fd607aaafece7f1bd604446af55fb8b0e53dc0f54d0580663f9a18bc3171a0957b626e84cf122957aeaf595ecabf357e470e810f1b0d57e608981151ab534767b58d1d1afd4b0e0318065258557de49c82a71251578e5b88cfb16b9577eaef95e2abeb34a41d555f384f209d47b055f190761692af7c109021a3732af6ca2d147a0aa447f55e39546578c54855dfabbe576aaf5d5eb144e0ab447b55eb854e0acc47c55e98b0e0f34af3c5a50fd607b2066c09f005e0332910c60524412dde26e84d716ed579626b8ad6abc70aa448854f98b0e0f34a7c55e186d6243aaedd5db1215577e15982ad1519577615682b3135114862c185209a1f004468755db854e242289cd0ed21e208b416083e522715766a9695d7909633eaaeacca1221e4f3a6abc0b90caa355a625c3e31895574e1eb8c5098970ef462555d183b2067c0fc430b82b60c2ca9655cf8e0e1dcaae6c2e12b39572e2f285ed0eb51a8601086a0ab93018c0d042138be2084a0cfc147075503d607a819eab870054a24c3ef19d60a840d24353aafa51220a3c353028d21061e48840ab7f38546bf81031cf54fa600693e8ab7b4444ad040f7801a002c07b40f5802a004c07a55b7839e56ce009800b02d156c617a83aaab5f19f4a48c7110ee1051e0a394498e060bd2997c2e107a652428f7c3b72891342e1108d0b00d2073261ac22b23dd079661a932f03c956aeaad83f6a8130f54a0455a98e0e44a2a98c3e52a61533ea678404ab4b4feca598770ab470b84894430d875e0c3219fc03d04c509c6138833eab3f134c08d559d84560ed43d352458b964912acdc369061922061e288809a430db46908cb098830f146204d1386ce344aacac3c50755564e24595a090830d9c420558f8d6a3dba894c3b7225254b2ac4c5011cfd56069f8957d802a004c07c5577877a518a1a0c369068151361e8944caaeb0f14340951d222d55ce33b951d0ee155c6178835a8a1f143c38252f78ec24bdc3b1556fa06239940878dd4aacf005400780caaac743c48769138a8131624a0451c587664712ab0c7e12a59556e887952caaaf0db49998cb0a253056c89448cb82f2232aaa8c2ef06b9553e33a876eaa9b05d40db55458afe5512aa5c5011c39551e0ad8df8aa8b19ecaa1c7110edd39de2bf917d0ee619a433d8e76aa830e641ae55198a0e145a9c3c3e7270d4cbe18182fb265e))))) (q (q (q (ReplayFast.packedGroup 6 0x394e087804b2731393e22f812f2c0537be0138dee9c97141c41b94ea9c930ccc28d86069c8f22648d685ff196d3916026801d036601f2721c09102cd39061fa8c0a9c7711d40e48e39825e026271bc60d27fd38d63a8832a9c5b027413a93088cb718fc356865a9c5701240d88d5a9c370084993465991461962709c62925661c2245bc04b020622da707c03904b2383608f902c864b01041924df58036044403d4def893e105a6adc44f27a93416298942c98cf118c9bb48938c161d9c449835698c70efc3b9422989da13e436f80cf1c42318c27c84ed019e356c27c84ed019e319c36d84f30d564ba41148def00b64d346fa8d051cb638ec72985d71c1a384a682c5d3019e37d47078e131c5a34147154e13819e180431488991cae016c99a800d1fcd383e2e980cf1bea383c70d8e0d80b617fc3148899266a00347064e0f80b6033c7168e2b006638362ab80929beb016c9a68df51c1a38e42208e369c1b384c7068e3524aa392c958917b1c1d38d630085d31019383630085d3088220347064e3384820802706c60100b6327413780f9001a024c9c481cb1c1a4a0c7244e139cae11047274df59cb611046378e529bdf08a427992e909f213b40678c670db61aac6fa8def1c6600d42108e130ba2396c71d85ff1be138ce70d84411c31384e2e992e91c2638e43008df09c2711046378e189be3203495c4def9be211046378dee9beb13e427680cf09e61aac70985d91c5a37cc71a8df49c5b38d471d4e1389da13cc3558e131c7637d47198df322a2175c7294e138d56174c7098e391be237ce0288df29c2737ac2e986ab00a6384c6f9c2751fd508a627992e909f213b40678c670db61aac1148e311be638b470885ff019e17643148899235a2ccc1208df51c7f014c9604e2d9c62396c7168e3584822cca6f9ce1b088237ca718c05f2c0137ce6f680351c3131be01a841e98cf1b8c70a422980be08a414b80fb28ca4e3a631c4f909da033c36f86db0dc613cc3558df318ce391471a8e4718c611242278e411c7e4b9c005841e98c7318c6378e410c2e4b9c219801122ea39447214c6fa46e3392633cdf309f213b406786df0db613cc3558c67009a31bc71889651c46384c2e98feb05522cca718c4ed09f21b7c0678e2098df11247104c6789f213b406786df09e638c470d861725ce10cc008800b22ea319c6378e671ca316ac2964c67889e39442d5841f18ce14b2728c41f1c9d38c627c84ed019e13cc4b281091c3650346f54df389f213b406784f3227e386c27984ed09f21b8c36d86df019e1aac6f984490bfe013471185d323e137ce89f8e6f1c8a39644618df3021224244898241088638c48a88e50a0071e54a524ff98702548a7f6c6b10c7e091c32d4feb8c02471a7f4c79518b64634a954fe582aa4f5c98e4fdf877a0b342034fdb8d1233a279dc3cd0b0e464279cc60f0c793cc61e1857d28ad39761f1878a9bbb164c1f081f49b9b05cc8cc8369279936de8a793ac8ff31fe49d64daf84822d126cbc7672ab21f1c4034d258e963f02624c43d08452b762788fb495af016c04948b7813a09fc072489780364ad23d6c01f00f51c26025807a8cbf096469245bf8c16476a1b8c333249d07fe55f87931595038e2de8add01c61d2c31b85e52d061eb42de909521361b2436390230e1216fa071c74b0c1e1d143a685d10c7217ac2f285e92d061eb456b85bd0b8a18dc071843f03fe1fdc35387fb114a1f1c3fe882f116e0dc432f8709825e3ea232fc74b0bd618dc2f296830f5a16f456b860f0e8a1d342e885c50c7217a4071843f03fe1fdc35387fb114a1f1c3fe882f116e0dc42dfccbd05b90dc621f88970b7e197c1b88dae8cbf418c364900c8b7f4344364903886e310fc182837120521c2420785bf0cbe08e41238e43025656321b8c305005a090436490ab189202640d5882d06e20ccc157924f193a4012624c12b024a39b46248e9a912f3fa4864905f218e429481a830507ea2acc1b8889703562a4404c823f025639a20ffc74b0c1e1d143a685d10b8a18e42f586370bca17a4b4187ad0b7a038c0ff8d971fd2417c863802d2759365e6cb8daf9fb61b247f64d97805a0d5c120900d275a40e20ffc5bd0bca17ac3a581ff025e04a47a390a5230639720ffc74b0c1e1d143a685d10b8a18e42f586370bca17a4b4187ad0b7a038c16e823906ae3d22071d04f21023f7c83d907f0d5e1b24363830520fa405c83880e3025e419c16d82dd1b2e08e40ff45bd95ae1eb42f485e50c6e17ac31c85c50e9a1d14307874b1b5e16f46db90811fbe41ec83f86af0d92007c83e9017275a038c3fb90670d4e1a8c6cbc26f051e32747fa45bd8e96183c3a685c50c7218dc2f285e90f5a2b5c6d785eb0ba21d146ee8d97215216f422686c71bc116f66e68f472cb60c1422193ad21161fdc3fe92ab0d4e22dc7988709036216f44169283066644bc7fc4ddd9fd23764863801f088642549558f37036220b41998337225e40026cbc74b0c1e1d342e286390c6e17942f487ad15ae36bcb4185eb0ba21d1479c8ddd1b2e3784182802d0d92080c6d187fb0ffa229445b8709081e16fc32f8239048e4e5c6ae4f398e96183c3a685c50c7218dc2f285e90f5a2b5c6d796830bd617443a2844300423ce484d8fe521321b2418293ad20461fec3fe88a5116e) (q (ReplayFast.packedGroup 6 0x1f8c430886d0942158428b57618b2657fabafc3cb054e57526a5c3cd055a352c783566387d6462a11ac2352cc55d7626e85a6a31305d4afd41f187d603bc0f8473da3121e2a0ccc50d0332150239cc73d0e72173a931d263001e4e229cdc0af273545161d980af228a5942b84c7952e115d3ea75974f18a15d4e3ca9752a0c708b4831575b845a5c2c1609063853244748318262aeb3164472e510f8766443c1a357578b2a1e1a87dc593231643ec0fa5755879a4f369e681eaaea70f3c622548582b65212ba8c17518a55d3e43687eeae9b1134392425f84aa097c1d551bd803e045422391bcae9716443524ff386760cdc7f94f1d9e420ce478e572386065c8a8e5c7730aca472aba4c737032a4b92a02c5d7009650146ad537780ca4ddaaa4c021089a012caa445db848602ea03fc5db089a01fc20b5747813e00dc87d545d87861c4ca2e5745878a310465e87752e8719ac2e751898c2a4622634c73118d14d0601486291136055c9a04c31808e30c2ba0c06708695cfe95c91cf28455cf6320973b8c2e173a03bc047003601dab9ccfb31d0e042c6c9516d8e6245b2885c3ef2215148e28385830a4557fe2bd84ef0b654ace2c395ff0b41178603e92b30bc1507e30c828f0686088a816c12120594e2e2f987768c87190c050848ea6e7111ca0f52d7889a4e2a450c6010096176400f92d70436228403e836926e65002450c5d911414b5e30085d925ad383612e8e0cae6f012ca0b87acae6b16543978786ae670b2414e4fe7824a3f9a979c06125e55cc608591beae5f00f49ac53e18da204549f0572d8d9a18b2b95d499098e107a7a2cf4506ba08820dec141037a00c437d5729806e4f02b93c3672a555c96309924eae4706bc4e689830302275a392cca70e4a37d23d6c04b0f595c860949254ae3f17fc845571d822a4f72a90c6c50bb600b41209520ae3730ac5c38689185156fe095929caa7b04142de551b879a0ecc0f187e12b7e44ea9b5c15503bd4d5615c84e123214b0e1f2822d05d2441474881dd2cba546c00b92c32a794c6e1d2839b064d4a260208c8726d64d522dec23f2635030e30785bd0c7902fe05f80c29e133c246c081ad1d6148960a990aaa0c717c4abc4003a512000c8df5059801e4892608d05920c63042b8cc491099e418c60c5717829a4382b8ac37526e15c4e1169444ae2303bca84570f8162552a8c6cc5b231a0d1ab86c4e10b4d4c469888886ae1708b4160829eae130ebc1b683f8a88b0faca225707a9f2483c13c9486ae0b136caf88cbeae07165c91b57018b221e1ab7fc8872be71f84992434787660d1a981c0d52be507160e29302adfb16648c04fdb8f223f6ab7cc7912df15bb61ee96ecadf7161465f56f987b23f6ab7bcf631fa209fc74355f3abe63d5ab7ac4f71a3d5bce0b99242ab1b1614ac647d38fa61682b6fc2d12dbd5bc61629438addf0ee498e56ed86e64e8ab75c3db18a10d161a283aaa7b34f6444354cfa99e026a3c4c3e30f115ba635e8fb4adcf1d5c2014db3888a11446d956e5818a130a7c1cf7107ea3e0ab71c50702aa5b86a738834ac571e54b1556df87c244d2751cdf709363a8ab6ed05d209a110482b56dbac0a32c2b6cc5852d5148de0779236adaf02ac09b56d5879a59aa3e6c7cd1ea95b4e1e583faada30e6ca5e54efa9de53b2b67c3b90486078a6abc3b91aad5b360aa8efead971fc40f656c98afe130a883c3cd0766441ab63c0ef1e055b160ba8f1aad870ecc79d56c1acea54b2b40c3e31969258eb4084d512c55afe2248db483774c740aa81ba9117218444556bd8fd658fab47c3ed2d1d5aee8c683f8ad73582c44356b787665ad62d096b3a25a4c72b58c7e126395abe1f782a0ad470f8cb5156ad8aca47dab55c1571b995aa62d0912d19611fae3f585a0aa830fa41bd87312a82519ab53c3d72cd95a960bc8fe4ad470b4489a56a182a606dab4fc3e7031a4e8ab4ec3c50cee1dc2a37c3c528dd5a6e05c8df8a90b54b4a428518ad330b44a2c56978e324e8ab4ac40f1f195a4e425952cad2319dca64568f8d320a7ab46c3ef2a095a2e389968987860caa62cc2e907d23162b41c4431b1559f604781d6a21f443c0f0435985d20dcc1ee8358a96f0f84a5b56778c761bdab02d12d0b4d580e1ec9486ac030eec1c094bea4db0fa4936558d89ae1692a52c16d21bd400e2c29002a9470554b3b4e6b8a2639aaa32c0b11c51515e2c7853ea7eb0f849fa53ff86fe477a9eac2d128e54e661fa8f68a72f3de41fa8f669c671774719538f84820d5a9bbc29701f14d761f59504a69b110480b5309877a528a96dcfb708823e3a95acf8f1f3a110c6c452ab8aa2486a921c58707a6581291bc3eb21f147c60aa8eb8a3b7113c96d51c785864daa7fcc3bb1ff146ce27a85b4a2f71f8c880c86d0a2d43461dd8406868f0f3c1fc4343868e0d0a865c6410c8a0a7a863c5c30b921a0a855c155132d01de0818076a153011c085845100f541fe024907ea1371a9c8d69101043542663618adea1171764314507f803e06c403e50718b2616c2833c0af121930fe24d8c3e9bdf176c6f7506389aa3032830c13f2365417e8a880c5190d416626784db183d413e21f9243271540e62ec8cd0a01b15f46314e678082562c9f64e5b8ef630b2709c601022a1b447094e5980ba4d7272bc04b1fd5) (ReplayFast.packedGroup 6 0x4f94719843d1c4e49cc7e644b780b23e9422b85e90c22012c25b8e87272a50347d98fd1022a48fc7df880b191a595c3df8ec119663c6225bcfbf00b23e9422b8611003e595c78c8ce708e31d5c7c3414f84ea01647d285e308e238cc1ab8fcd047212dc2dd8fc72532053c7e88fb3089a5dda2ddc04b0c02113c3d586a70ce1053e02c814f1f4914e63ab8fbe896f124425c95491f6511c613a804b19b61fdc3ff86a70f7e48fc95c821918623f447e385f9087a11347df8fb30dbe4a94219852d1ca212dc27d4243805a09d4a14809d2af61fda02cc5bb048610f402c8d93003e111c2218fb31f2e3efc9df85e924c2389c760810f0eae364c7c381b31c6e14e47e84059848610f42dd860b00b211c47cb802d087e3ecc7df8893243e3e1c2ee8805229e2cd69d687678ea23f522eec2190ece4a0c1378e871e32016c96a938888e3090c21e85bb006a4c3a121c5bb0c16016415281fb0bba364c2388fb3112611dc61c8f9708364efc7e682671c4e090c8c189270fee1a9c91f82191fa20ac436f8b34987316ec2ee8d9308e23ecc44984271c9239c22eec5bb0c16016400f8d971f6630e4713941b021e394c2ee977704de3f347ee8fd09b2f007c2dd860b00b2496408a8fd10f5a18343dc87b7229e1a9c71982191f9a09bc9374c39803e16ec9df8f970bc630e43db87f7109230c41008c9f1d0e08e424897ac9873182c02c86a7247e08643b38fd104de3a1c36f86a50242027c07d933500c6494a2ddc0591f8e17646cb8c391b26007c709941b0b763eca61ccfc71b2e11c47d98c3927ca470c3fb4d979f8e182c21e8449088a11046c98fb31f2e224c61c8035012a4f9402d87f71d0e1a9c3b34c399f8e389c2dd843d08823e5c5eac4b527d516ee713860b00b216ec6c9801f0ce21a9c61c87ab1d0e09bc090809f01f2018c78c909b248e01f2338c01f0bb21edc3fb889900f6080415b86288b7717645ea86a727064ae474344718c1649dc74384711f8e1764668867111324e0c7134471a4ee3a1c02d84711c4e00bc9c1811d0fee21249e0933b1f2d11c692c8fd10c16016461f823f1f2e320c23884911b2e4be43fb87fb0d4e229410c826f1fba16ec7e652f9804a38cc97c8fcc9b2f1b4c7ec46718da219c2449c60b025604947138e87047e00943b38d97112620142488f97229e320c7828fc69c9306f4760821b8a263f543a88fbe837b182c02c81bd100a215410d8e490b7d4aa6954935b1ce33e94738921f1f7d39c678c8e711f0d5ed603097b388b20252bd8c1152eed5ebe00f8e8700ca34447cb844d18f23e948a4846188c23efabbbc7ad239e5ddabd6c121019d4b2696485311f7d5eae39286a12f53389cba38ec0af4f1cac178835caf4b056c28c5789801610d2952c0a1095645d2692c75d1a4a1d8a915c2c32239265e2f385e50edd0c1e18381b3132d3fb6007800b0349345e30685eb2549127624e85dd2306345c7f648b784fe22dc9158c9caeb7076c05e965caa775e246585529aa52131210ec2c107ca08b414c821d078a5d6c05e81db2a755d6e1e283e5045a59748b3975aaf470ecc8c757a18d2a45aabcfc39f07065a2abcec367221d021e02a8086a21716648854c11ae323042a5bc3bb296d196e2e9865aa3b7112c8ed48978096225a465c3691195045e2c38116a3930b3c8e456fb8f225beabbbc04b247d4b861be97769cb300c472c41998b2e066271fc47925c131661bb8c588c87111471f44b18962190a974c45f25d107961dc81e49a6b4afc69a54178096505a67cc3e519f130d61da8c34ac530e7cb144841875e2102a0dc025283543ae1bd90eaaf37165439c878a8e7b1cf48c056bb87c60a82a34d6bb0b454c0e1e2868128d1472606291c8a34750dc13c94c29eaf00948d182009cf34c0c7ab8e8504ee39e291dc055247e3f4491d8fc49a270f346898cfaad2b1344b4a50f58e26445a083c3b3079a161cb6183fb020e43d26a6c3b302b63532bccc58529f55e5e3ca9144af2b0d9c63a579381621fc2bc8c3b31a9958ee1e7963aaf1f221c63b578d876e219ab1dc7952c755e2e288943c9fb713847ed47f1af0e03743f8552f86fa54babc4c7e12a9f221c62b4f3f8e9e1d1c1964e238b2607d2708cf3f1c46090e1218e1104823852a08c58723314cce15383f6a0230ecc99993249fe750dca0894c29fe315fcaa74f218b0e0fe4b22883d108602ac878883b03da169406a84cd02693c7e1538c749e3b3c847f88f1d1e3d3fc619e8ff31fe13c868088ff31e4109ce876883104e61e02bc3c5871e0d5e160b98f1aaf071f9ca25534b85c24d2abc0c44b0c495dfe28394849df73bfc77e877b1df55df60fa83eb01f1347e2798d1eaef71c7c1a057799f3a3efc28f8f10aeef065494757758aa646ca9e4c7a72791555e1db95569e9b139c2da4f3f84863d3411f8f708487091c1218f3e86830b841a0532f86ce4cbabb9c6632ee61e342b2856f0eea0e6c3265773872e0e843ba85690c995dc61b395a2aedf2594bb6c4dd09b625dabb5ca0709aa27ea792d76b1af23c940d98ea6aed75dac6b581b11dad5dae0d781ad1b595da62708a82aecf173cb9e860d08f55d9669b829e8197004400580caaec70f842c992bf1bba32240ec83bf190a44d4202825306895496a9281ea8ac30ba41ba832a894305549b5840f0fca))) (q (ReplayFast.packedGroup 6 0x3f442fd86b92115089e0018f5300a23d8c0868fc71d8200a41138fcd0d8a38cc8a7889b021a3f1c18384578bb217fc3134275821a3f1c0018f531d8200a471987ff0f7e1b140288f6319664f7478c8fa519163efa113c0031ea601447b1810d1f8e3b04014822704f23f4430c826f0bb217bc9398e27020a027411f8f57092250bc2104227844e364c023810908ae3f349398e272a7a505413a86b90892002c7e892e71f49115e3628e3304822072113c0511ec600d413a8e27044e0c1e89f8fa484eb1764082809d2a7a08fc7ab86c509224a147e642278bfe17649398fcd0d8a547c7194003821a3f1c76085f700060004011801d1c4e364c13a8f632572202c42c82271f4a190c7d9846b25fd09d62fb804101aa0a9466d805f1cce522c9ab8fa51f9a18643628fd104f21a3c18388ad087a216496040038bee010406a82a5021a3f1c66d80031b2609d402f8e6726ae3e9430c80531fa21ae413c8307087a4b04ac388571c4e22a4a45868f1f990c1e8a88e3120be04dc20d84f125122e2213ac0031b2617dc0868fc71ec64ae4402880b0f8a21641138fa50c863ecc235841b22a24bfc7e684911c4e041404e85da844f17dc2a240038bee01040868fc71d82042412281b3035a3e1c78c80031ec64ae440587bf18921c22001c34b257601a411082271f4a09bc2fc844900050916122843d04ea3e9422993e11f6509d6122843d28461edc8d6973f1ec60424038804101aa0a948f993910c863f347e88fb32afe190430c956b09661b6c130869f0262323c2804245a8461edc8d6973f1ec604248a8913f1f4a47cc3218fcd09663eca086c3071eea04347d2845722ba3d8c028814fa7963d4a086c3071eea053c74385e91d8204347d993bf08d2389c01182751ec609142109151001616ec7a94245a77e389c04e810508d217a424884b3048a3f3213ad3bf1c4e027408284690bd201447a995c122a23f3424882458bb61f0c4538e370d1e3f42086c5e9048a46d476083071eea053c743810d048a13346c98139003a111c2718f631f7e1d5c7c382751c8a16f447487b90b7207348a78cdb00d245e49de8f8726f63d4a183cfbf060e20ac6c9446da7223f42183cfbf08da3b040a784b71f6601c42ee8fa50eae48a49d287511f0e07347ea8c33060d17762238ad88b7b111cb9844b788da3a1c4158d93277e389c37585e9195238dc64986131fa23e9445b8f62829f12dc0a78f531f7e11b49e5414f9d82053c7b185bb80523efc4158d930c26089c3a8875706663f547c38275105912764618fd0848734447e6414f80a23dd40a78fa508ae50349ca8fd11f66090c08f8e27093a4e947e6414f80a23dd401485e9029e3ecc09393bf08d2389c2dd8fcd23061fdc3538c9d04de03e400684228b7711a4093915a897314e47c3414f80a23dd40a78d930486111c080811f0f5a31e471387b91fa2453c1488fdd23063f3225bc5e9001649747df442ba3ba3e9213ac1b31f7e49847604243819a3f1c121824588da3efa121c0cd1f8e01447ba814f1b26090c2f48913022258947134243887a111c7d28fbf281a459491492610eae3f4428d8f191d8248847c3414f80b6048c99d40cd80a23dd40668e270076027c08f8ca51f9a1b0c0a78d9300b6090c21e80948487016c0288f75023e00ec30085d90c5222649c197b31f49053e0668e2700a23dd408f809f194a3f3436185d901aa337400f845119ca395c44d889904de453c3538f050406091411e882108563e94033902e819b03540288cdd019a364c025845102224e14b9b40cd80a23dd402d8123268a01662378fbe80a301647d2814f1b2601447cb866d1f8e03347d986d104863a1c61b8fd104ee09d4080811d0b7a389a13ac0511f2e053c6c980591f4a00d4bda4243829e364c02c8fa500a23e5c3368fc7019a3ecc368845904ea4ae4a9e810d100e389c40f9273057609047e640cd829e364c02c8fa500a23e5c3368fc70c0217649748fd10d7203346f88e86819b053c6c980591f4a01447cb803508b23f9a028c14f1b26014474382431f660494066424380a23a1c0a78d9300b23e941218fd1281a10f42328c3f1f8e389c30086d1266d090e0288e87029e364c02c8fa50c0a1afc1218c3f1c4e00bc08e93371f8e1194954424380b23e940a78d9300c210f422591491f8d03360288e87005a053c6c980591f4a4e549748fc7019a3c143fb86a724763c646338fbe819b08e4120823f1f9a389c25c80cc80a301647d2814f1b2601841218e27005e0144080810d26723eca028c14f1b2600b402c8fa500c201447d984cb25223f1a028c14f1b26090c713805104ea035402c8fa5054a085422f92e902563f4414e923f126e20148a78e331f9a12e42078938848701442f1814f1b2601647d2823f2852041404e87f71eae1a9c24d923f1f664ba47e8414f80b23e9400f84b71f2e16ec7e386110bba11347df8fb3228e4e5478c8e87029e04241218e268bbb16ec7e384b71f2e178c00f804b00b23e94a0d8e27029e3a1c9ca8fb3022a5ec4aa491cd1fa2124424c823925323f320a7c109029d16ee25b8f970bc6007c02580591f4a180422795210b7622d47098fcd04de3f44ae38fb2896f007c02580591f4a12dc7e385d90c02177491f92b91fa23a1ca06843d08a6384c7d945dd803e2014353914f0ce2) (q (ReplayFast.packedGroup 6 0x21e07e843d1f0e000c0438e2703de3d8c30088a1112e3d4c3df916f043107be00d80fd087a04347d2804d282a3d4c087806500d23a1c78c81b10489021e07e843d0006021c08681ee810f3e1c7b188a11ea645bca458fd51f9a175436280871be63c64ba38e8683df3e947c381ef021e01a478c81b1048e3efa0f7cfa503de3f442ff80fd1ea6007c4618e870b7a097e7d9824388ce3efa087c20b1eea04347d2804d0bfe03f421e800319b617dca368f8703de3f441218e270036043c8f9807b1f9a1efcabc889f13ee3f5433f816f0dfe1bf4256825f0cf21e1414a86a484873e9403880fd0c46090c78c81b1048e120c25a93e2848f17fc07e843d08ce34447d98fcd11664dca121c003007e3efc0df919c8433227c4fb8fd48417082c4638fd0841704347d281ef9f7e013407e84671f66334c98385d30485043607e810388aa3efa07ec003007e45dc02bd545084500a62e18422803b17dca36400380523e940f780fd1e32015c081801d1f0e000c7ba810d1f8e3b041058fd51176328c6c98f63006a4c7c6f68fd1025e334c7d9420b83de00a47d2801d1f0e3efc0868fc71d8248f46c993cb08923914acb8f5283df00a47d2801d1f0e3efc0868fc71d8210f423784671b263ecc722814f8f7e227cb968fd881fb03f4081c10d1f8e17640a740fd80523e9400e8f871f7e04347e38ec111764b746c940299f7e1154014814e808b341478c40299f7e1154022801d1f0e000c7ba810d1f8e3b0401485d9233e453c44d80fd1b2600d491e8fd50c4e040c78c8ca3035e3d8c416861f06e1040e9c49657025e185c7d986b71fa103f6022801d1f0e04347e380fd1ec6091c45040fd9f7e115489f4045803a3e1c7df80031eea04347e38ec119b617fc30085fb1f4a3d8c7e8845527da322c45f931f051e3d4c78c851b1b2644dc8cf8049035a04fc19980fc803b000c7ba810d1f8e0074020c5ff096e3e9200ecfbf00063dd40868fc71d82336c0228f630432364c0f7801d1ea601042fb820b27da0a2c67e820f1f4a01940348e2704a211247438f19283e040c0d6846c843300d423781cb25b107be7df81ef0eaa3f520f7c0031eea01147b18fbf021a3f1c76085770fee1f54229830f087a11247d292bb225e22fca9c8f18808b3b040f78f53062a01146c9804b08120034005803b1c4e12747ea85770fee1ffc35387bf04321eb495e826f020203e4743449d8eaa3efa204c1ef1ea604347e38315008a364c0258ec100523efc0018cdd0812389c2298fd50be6108c22a84671f4a3ecc98385bd282e37d2229c10d1f8e17642298ec0881307bc7a9810d1f8e0c540228d930bb23b042048fd508a745642bb4409821a3f1c76080291f7e17cc2128423096a11547d98fa5019a16f474340459d8200a47df80031eea00d4237923d25e2072c96e80972e423f547438f19008a389c2bb809d20c10c560f78f531f7e000c7ba810d1f8e091c187cd93006a0c3a123c43d021a3f1c10a8fbf00063dd4025844908a23e947d98247001a002c01d955d1c4e0c543fb86a7043209bc96896f6862b3efc8c185711f99091eae28fcd062a091c5ea8e26862b57147e6810d1f8e3b04014821500063dd478287f70ff61a9c452821904de0c547e896f70cb6114c24885c308410c5637186170d46171421141ef893a07ba187c43d0396025c71c80611f6611147d241ef80063dd402085f7041e336c108830f22e63f3467e8e2708123f547df810d1f8e3b040f78d9308de49540e58e39059e42647d941ef8baa012c011862b062a226444f83330d4e1efc10c807d00f64af413781ab035a04047438f1903de03d225bc6010bf63d8c7e8806d118d11663668fd888af190c7434227a27e3d8a001c2271ea617dc00191b71f7d028e07c81ef014509d68ee8f628007089c7a980031d0e04347608d93003a09d422b8fa508b2127621e93ca88b33d8c6c98fc708b2114c24e86171fa111666c98f63009611647e344579b2609d47b1804b021a3f1c760801d0892115c22ccfb30da204549ef4457821a3f1c760801d044e3d4c22c8fcd23e6043c22b44598082116224ec6010096010413b88b51ca6174c7138fcd097e09848164275821a3f1c760801d044e3d4c24e8fcd04ea3e948f98115021e3ecc22bce27280e3efa13ac10d1f8e12dc7e885fb093a3f3436285d300063a1c760861f08ae114c3148fb3113e1efc13a44b78006230c743445388a6487224ec0031d0e12740868fc7044e3d4c35c84b70f7e227c27193f91f65138eaaa95c0896f04347e382271ea6010476082751f661166ab58fbe84eb0074228811518f232cc7d292c91e31089e0018e87021a3f1c7608029044e11647e682751136453c9f28d111c4d09d66c980511ec63f1c25b8fa5089240e402682751f66505435c8e271fa2027c0909376896f01447b18fc70c3e115c46184b688b3364c0288f631f8e00a43628e33229e226c13a8fa50c3e115c84585fb0939115e21e921c84eb1124b8f422780a23d8c7e38227229e226c13a8fcd0d8a116422b8fa488b301949b0427580a23d8c2ec841b1f6633447d2861f25e5089e9f28f051c66389c11c8fcd097e48ba001c10d1f8e000c7a985d9044e09d46c9845908d63e947d986432482334213ac227087a000c7a9810d1f8e011c084941504ea090e1218e26896f) (ReplayFast.packedGroup 6 0x3c62020c01d00823f1a07ec01d1f8e000c6608f9681eb000c7cb85d7280101e60018f97003a3f1c2eb8859280501660e19262803b000c7cb801d1ec603d46c9807900b23d4c0288f7501fa3b0408181c702124abc04c8e3900c204a47d98fa51c4e47749288ca6821300747b180591ea601447ba80f51b2603f47608103038e01e40018f9708ee11947d98fa523ba215482791311f9a327c65384911c4e04a490941039f7e00747b18f8701ea364c07e8ec1006201e423c9233273e3c6202ccfbf02060164760410381ea364c7df93791e3211e403c801d1ec64edc9cf8f8680f33efc3ab80791ea6007407a8d931ec63e1c9bc8f19066e0d7c5624079887a03d46c9801d1ec6000c7cb80511eea040c7d2843f1f661d4471d80788207000c7cb80f51b260184951875100f301e476040f5897200747b1804b00063e5c010810301ea202c3df885900fa3efc0d88f19245210aa081c10b1ea6000c7cb8021003a3d8c21e8443089a3e947df8fb30c2248a49ca934f02123c6207ac01d1ec6012c0018f970042040c4248851235a1f0403e807b1f7e06ac0d8810101ea3c649148fa50b7e146c53a410382063e940868f1924523efa086c1031f4a042c7a9801d1ec6012c0018f9700420cdc9418883042e181420b826f1fa23f747e68def0932389c7d9865f272a04267ba8ce71d0d040e0858f53003a3d8c02580031f2e008466d887f193a497c78c826f0666043442d87c1020601f403d8fbf1d8206ac080803d0282059c188831f014603d60858f53003a3d8c02580711d0e5ce40b7810908e6345c7ba40a380c6028c07a410d803a09d2085c01d1ec6012c0018f970042178c08586a11d8204343dc87b72262453c8d6835704064eb411c82f90602043c7d981ef272a10aa0f7cfd50bce08e40018f97193e12448d686a7003a3d8c0288f750bc63374743816f29e63f346f7823d0ca2389c096946b22963e943058c9d0b7e1e7c13e850710721be20b7cf631fa25bdc9d0410f80063e5c64f8491003a3d8c0288f750096008439292d71c4e3f3401b92991c1a3f449ce8e86821b00747b1804b00063e5c085802100e241fc03d8fbf1e3204040868fb32f565ce2086c01d1ec601447ba80031f2e1bac2398b350ffe213c99e8c9e821700747b180031f2e00842218fa51f7e48a478c875103620cdc4168fd48207110c722401d803a3b0407ec00304363e5a066c06d26b1021e2ac81d680f3144c7ea40598ece000c2898f96803f4c7c7e8401d803e00746c9401f80b23ecc0018f9719b601c4010844d010e3c64024801f1ea64edcb97916f1f0e01947ea81b12e72177c03c87b92262105c24c849b1f9a522c713401f810e3c6402c8fb3003e12e40018f970bc60124226802119ba41fcba687b90f6e1eec2838e272262453c8d6886925ae105c1008fcd0922124c11c92991fb23f4435d80cd02160a1c272859d10ea1482066c0031f2e00842f182010472113420b849125ae3f3494c8fd1006e3a1c9e081012f5d021e00f851b0c2601a4043843b1f49021e66d80692e5e3d4c8bc8f870c2634f40a080031f2e01647d9844d004201c4213804d2e9a5eac7138e872e7200dc043807b08fa1ee40df86fa80b3016400e8d93003e146c30980031f2e336c3de88bf1f9a3e942218fbf0ea23f5407e8f1902063d4c9a7972f1eea01940668e868207000c7cb802108e21fe483f40fd8c263efc3a88fd5003a364c0018f97003e146c45f8fa508861ef466d917900d23e1cb978f53060a30cc55a401f8a72007a043cfb3021603540018f97089a01c4086401f8c26000c7cb8f87003a364c00f80871d0e03f47d99739089a040c086c91302720b24ada828f15be3f343588fd08207000c7cb844d008e00848b88d3d1f4a3c640d8929a81fb021c743801f003a364c7c3861301fa45c469e82231f4a3c640d880031f2e110c56d952f133903f67c383070c261ef47e680031f2e008422180cd1eea0a3c375934f1fa218f47a982870bce21546db8fd4819b000c7cb8443004230c43dc87b7229e46b49c782871ea6502c7e84087803e00746c9861300063e5c66d806524fa230cb978f751fa23d4c0438fb3272a1ef47d28fcd08860134301938f235e10b2043c8c31fa2000c7cb8021089a045463c8306803f007c2308fa4803f00746c9804d087a000c7cb8cdb003e019493e88c32e5e3dd47e88f530c06178c21691bd283621547d98e272262453c0909728803f007421e801f00b311cc7df401f9b2601340018f9700425ce4214807a803b38fc7df400381fa000c02c8d928007000c00e8fc724c23efa00ec0fd048600747d9801f27c63d4a00ec01d1ec604347d280fd087a01c40018419010e3ecc00f8f53021e51b403280691f0e3a1cb9c8f190c86214cac1401f803a3d8c0868fa50bfe007c2de8e8700ca082c6358f74810f090c07e401d81fa090c07e80cd0832021c001801d28da3d4a00ecfb3003a1efc44f860101fa10f422c908a819b00743df889f01fa10f4001867f1faa1754a00401d81fa10f4038801d1ea61eb41218fb3019a5ce200ec087003a000a043c60101fa10f40018f87010e22847ba8f53043207bc713825902de3f544fb8899235a10f48ee81031f49086630080fd087a000c3db87bf0d4e227c95889f71e323f540a0832483df012c21e8df504bd)))) (q (q (ReplayFast.packedGroup 6 0xb2c874445ba27a1e8c3b744598de6115e385869288ab13b42bd86752a8a16cc2b791272c4a1302229c03b21f910b62bd9070885715f42d84429883e1074005936c8833486c29f87332439105e41b851688131334a6b4371879e555a1abd789083d0d061d9836d064b4b2c658431f86d6404218cc15522f64c9218ac71f00010c461749238805b15ec016430f85724712183c2ad23890c061dd91d8852f0f0c38991d0852b2e2406e8a8285230f3c3b2822b07624f22147d0f121da468a145c2af0f2e5b0a143c2e92d110a0eac6827da25a5e3213ac22d0586547212fccb124ea0d02123cf791f0211047bd424580ce4592121c57d0eed08f6583879515f9089e1d8963a844719dc379421b87c60efc2bf873c84330e040b24217825208cc054420b845a0a8a100c39f223d07be2ab907083871384a7e41bd82b605544e8416f8c1e038c9a8405580aa49920a7c3990ed61c1208ac4eb0275043e2c9810d8afa13e42d9410b8b2604262be85b28207466487990da81fb08ac14140f58706517204fc3af1a2501e605c8e2f19410196a7694ef2166113c6ea405187b23f6a022c0af1c5101062958578805b164c27685b280570facaca401f877e39da00ec57f0eed006637a86410ded000e027809d0f49000600e8fc700063e5c000844f1b26112c7d984411f4a4ba47e8843d0212175c00c8f531c9e3dd435c880d003a3f1c0018f970002113c6c9844b1f6611047d280191ea6393c7ba803325d201847df843d003e14c478c923b1ec6187c718921d249e45c404b9715043a4d1a00fc01d1f8e000c7cb8001089e364c2208fa5087a4c5a00cc01f1f0e000421e80031f2e00747e384411f4a04247df844f1b2600640e181c91e323b048cf87f70d4e4a0c1134019803e3e1c000843d00063e5c00e8fc708963ecc2208fa50212113c6c980611f7e56fc71380191eea44fc0978f6325263b048cf87f70d4e4a0c0224019803a3f1c0018f970002113c6c9844b1f6611047d292e91fa210f42eb86b90031007e00e8fc700063e5c000844f1b26112c7d984411f4a4ba47e880611f7e10f42eb81cb1c7256fc7ba8e270d7251047a98019a6fe014411f87fb1ec6207c30f9537243a3a1a000c01d1f8e007c7d9814f003a000c0008ad9003e121423f8fb31f2e364c0108fc721523a1c033801900963d8c30f802c803300740018001003e364c00c8f871f2e3f1c7158f1900423ecc8548e8700fa37d40d997a88033007456c80030002007c23f8fb300323dd47cb8d9300423f1c02081030056226c44f91310f7e317c70d88c100f612447e68e2709b2042cb9c402b803a000c00c8f7500823e5c60a8fc6803f00046c9801f1f4a013407e401f803e2b6200cc0191ec600046c980031f2e008404f889f0f7e30c4743806515b200740158fb308fe121408a861f00f100ae0008d9300063e5c010809f113e1efc6188e87003a3f1c44d913118be12448a7802b1bde4e3c7138f53024200e48f4402b8002364c0018f97013e00747e38899235a2b647e680f50db600aa07acfcd00323d8c0008d9300063e5c010809f113e1efc6188e87003a3f1c44c91ad15b203d4015cfd10bf632dc01540f58c320a5c934409f80323d8c00e8fc700063e5c95b8fd10c32027c7e6864101ea1aac08682970d45043600e8fc71f7e2b6407a86d11f66116c7d285ff00063e5c0008d9300424f9c74340f5803a18b47e3409f9f7e00647b1801d1f8e000c7cb92b71fa218640008d9300422b642eb86c50c5217fc7d2845b00da3ecc70d811510a21f0403cc07b005b012421d85311e3100660008d9300063e5c010801d1f8e175c7098fb315b20064015cfa5003f116c7df40198002364c00e8fc700063e5c723801d01ea3f1a000cad9021e00047e680191eea007c7b180511ea600cc00e8fc70c02000c7cb86d1198e132c7138e87023a09848fe4001803a3f1c00f8f630c0200647ba8ad900063e5c2eb86c50c5237cc44d88991d0e44c402d8def1c4e4e0c08e809f1f4a117c7d99327000249e47f5401f95b200747e3801f0bfe07ba00fc0191eea00747e3801f0da204347d9401f803e2b640018f97003a3f1c2eb86290c4a226424891ad021a3ecc24c8cc71f9a389c7df84631f4a190c7439337245e09847a9401f95b2000c7cb8027005a389c7a9948b1f9a007c24c810e803f000c7cb801d1f8e175c00c8f75004e389c0168f5329163f343628629113246b444d8ad90cb23efc31f846308ea3f447d28fb31186115a00cc0031f2e00747e385d700f23f340868fb30d86126400f86292f02331c44c8019005600b471386a71d823d4c0948259268e396418c8f191f0e3efc95881c926863d8a00fc01d1f8e18042fd801f1ec501e656c810f2b5a3d4c0b78fd1263e3d8c03c801d1f8e180436e80031f2e2b641008fd50a263efc76084631f4a190c0de8e8702460a44ac286a50b32466a100c6dd0c82000c7cb802d003a3f1c2f6845900063e5c00e8fc70bae189466384911c4e0974341416f80063e5cad68f5315b200747e385d70bf605bc3148899235a04347d98cc71c4e4cdc743828703df3e942318fbe821b043456c416f803a3f1c56c86b7021f3ecc086c4751f7d042e0018f97003a3f1c2eb81031c1e38346ad8f53006e4d047604109803a3f1c30082268207012c0248f632576) (q (ReplayFast.packedGroup 6 0x1cdc4bc8585079e0d1c2d2878107f60d942668685054a1afc2ed89769a2334ac6888d9314d254b42c387df0fc243c444397870b4a2dbc27082751801364e6888d2b2d5e300c141888117e934ae6888ba49a270ab4b694d119a22135c6898105110229e2689cd132d5e34ac1e7888109ae30c413a815b16fe0ab4bc84d2b9102229a689c4d71a2534466888d2b020a558441f8887116a169452f85850e7e2a12695cd110a8234ac2c28d5b8b4a34deab088869a575abc2a6952d0fc220fc45a8be50e6e06749458c3f085e5d1268bc3c92aad34460828a511a2e221c6884d178fc24694689c881176534462d2858511d35abc5e0454191d2257447489490a82240c1e695572ab622d44768c5f12a9334e3ce87c28a8323a466989492ede13342cb8cfd107e22d4a37969d19a2177c2b38551031e14fc2a09517287e1d14a77895099fb55844a44cd391d2334c4a448e999fa22044744cfd8b3622046494cefaa5a2e92673c4411f4d339606e8b6e8327150429e819325cd3376a968baa99b754b45d04419831e165c20c402b845a00aa60cd76d09c23062669d6052a5933460b2862f1d85331e26b87b4998342cc35690b6996f54b44a24ca9995232ce65984412d0532ce7cf844f1b0932a67c58f910892360a260c3c50e221302653c15b176132961d9860a994725dc26a896a90ff21fc4864c9f84fe3d7a64ec5872bcd0bd664e82f5245932762e585cd2459324e27e8fb499170ab415c89c898f3191c052848e98d70ae41568a4698cf1e2c3c694192b7931962c38a7898c3138426b8bf898bf5d2489f92e098930f3c4428891289e2114236431186ee0c42620c2a52a6224ea61fc56726dd30e632685ce8e771d0439d85ce986f0f3cb844c3189c2135c60f4c158132010a609d07323b65afc8324b35879e2b7e1ec96589533478c0544a758c221d7a4e8c9d113d20d9c4ee49f789ba135c60946398c6a18e42e749d186d60db45cf499d851a4a3a17ac2f5222124de394867c92271a2460f48e989ba5792462c5852b1a16942708c1e91871374b0648bb8a161c1245bc1952e2922d61d79726916713845db48ad8cee48aa454c2ef2b29229e26b8c20914b135c4fd405b81264e2402d81f2913f135c5fa489b89ae29e244cc37f293e1c4c619947304b658c244bc4cf0b3d224e34c8d2a911700f41354883adf6281a43fc367121d21d6b4e946f0e92531a434c3a12a391ed62c387b52f0d0d0e07d8e7e85370d0c8b386930535059e009800b02cd216e579879115e921660188e4290af2d243c88b4a90ab134ca2148539cca39843bd8e6290a30dac1b68b9a84eb0f1433b82752d39213e3ca8c2a90931a64bb994df0aca203c3968727105220dea899542905b32f4401482b881e168444584a49053200cb3348219f6a1ba47bb481f819e1e1471447c58f8a30143c88c06900f32f406988071875207665e97451882340c3969666901b060c3eb8008900f1c9c6814701876213840598655100e31dc2af84a310c6211440a8700900f0ec4443889110222114380c701071e59aa380c0b30caa09320a4c70102911ffe3cb8c288ff70ddc9b847f98162528a3fbc069034919f633e97428f8b1e5c3ca8c2e8f7b18743a14601845a0fb430083aa8f77135cbc947ada25a46920b7c75d0ec605bc06147ab8dfe37aa37cc3cb0df11ea61c295228f4b0afc9ff45c18f5217023d1c58715011e7e383966e8dff1bfc5404257909653d2128c25104ae0eaa3c2c0b1015e2cea3bbc3cf07922fa23b3c3cf079a2a2239ec3f31a111c961b58be08e130f341e58a448d4f0f7c1de822d24f63d722f1c3bd0bc5128605884d30941031e1f581d90cf20f0411682c30ce6471c68d80c70d4d1c0e03a959e8dff03745c346fb85de34da37cc3c916c91a9e3498e912ec91a8e15683cb045633bc63242278566089a0d2ce91220a0692350c6a52e363f4a347c3ef0b324afc92994df2b863452338c3cf228919b626b8c1c8ccf4444ae8957d05e9041e16690d0820b546c0838105022657a232fcaab05522a6232dc2e9044919662ab94928ca315f40f74643a1da47aa31fc3e3226918ae32780788c531cb4b8042718fda1fbc3d3882904e1189ea3986e92951093e327832903f6093a312c3cf055e439c65f41c58b260f841df9763038a10aa305c2af07964642302c61524d230ca300c22d07da1a64161880f118a4794381861d0cce48aa2ffc0fb1d1117eeb5c8c768bf30afc1c091de8bef0f6cb228c612c3d178e16694668b7b186c2de45df878a220420e96070be61dc22edc75d0ec21bcc38585d78c62544a2eac66f2ce5174e16594728b7f0b14a3945bd88763d6c03384ba8b771cc49dc856d0b72485c8b586950d22544caa185ce8b730bc4ab245778aa21c3461987130706544c2b8c7330eb915868fb8c3307861c4c2b385650cde198c8e58803073e1c143c386952a25151639987290b9d14e60a687070ac11486153979489d7431c93444e586ca31d2271c47521f113661d981810b165492265c6912ee5130633e8776860f0f2c18344bf8e32397225cc7392f365d5c1f686170d4512de88181f4895b0c0c7bf449d879251a2242c6952e6911f63cb970c88eb03ac23a4479aa1211c423ac0e7002d11ce159809e88e303aca81446f86ee0a1a236c79507f111960ad851688c3) (ReplayFast.packedGroup 6 0x1574616969d0cc21c1ca428bc0a1575adc507866121535b044ee50a7879642aa1a1d6af205642a45bf8343184242bc59c434393f60f2c8538342a1535abc81590a9215a42624d4cca1135142b68569064a15f0ec4153963aa15b5d7c8458b46a1570a9c9e750a9ad5e40ac680909906862684853d5570cc22f04851c58521375bfc2d15099938a2e2c845c58520e50d0e1a190730b0a30b4157907f82aa5e42839d6ff0b490d0e1a18a06a0cb5d7c4d94c7586d631d2830c3b32a5540ae5fa902b16dd40b65a8866115f940ae4f7902d2055417e1dc96b4a05b5abc8168c031652413e2c290398172528a817c54d164940b6b57866118065b645d2502bad5e40a66009011adf2300a7fec4f72ced3fae16786770ded3f7e4f1836713a93f6e1dc82e12f053f665fc879117f53f564bb893b0d1225e215bcb2905520adc5b94fd18d1230027e3cbf9056e2c9a7dfd5db12b93ef6b1a8b749a3358ec4bc4cb9857232e41598b04861f113ca024065861e5144032463980de18e4b2e46a98dee1bcc31895351a321aa26f9cdf311e50196032830f059a5164032830f1f673f7c1d082cd077a55ca7d8c2f10b9d3d8ea97927080cb0c3cb5d806511023d8a7d2c1651d850d368b8834d0696150a6e7c035084910be21786351b9d3dd634496029ec7328c49d89792df225da74bc1531261373e399862098e7454463982649a8f25ec26a89709a5746645b44d198462351a4b1c3d104bd18e63279590862f0c5c13145e18aca492a0a5c3a50296478a218c5670aca14fa184c22f0151098626b8bb281472ee4058936b13b90196187945101461534440830f0b3615441de806501360b344b185052d760c243a8877104b659ec130430980ca32f41848c330e2619ac2a2875a8613028c2a68881061e166c2a8806501360b344b185052d7609860b2809904c235ac9128e971349098604c967904c210c474b4065814615442a6859b061e177c44096bb077a0dec1c093630eaa08647ab87570ace1594b4e87710a0a258c184806522e234ac110406592c6166c282809900ca09846d08dcf1ad61b3c91289a484c359e43c88e9700ea2b82032d56f216637547fe90bd217610c403282612cb6012c2f0430984b63ec475b8f47061242aa218c1651baa3bd403a81bc81470c3c7b1809b197a3d8c18783bd07023d5c05196910cee5a742b385652a3a1c2c3a9853d0462173c30b86ee81470c3c1de8f571ec6028c3a987730ee2159c2b28c3f0cd614f49d98f750c71028e18783bd1eae0e141c08cbd1ec6519c3ac870b1a3203ecabe93e903b20f849f880a3222256542a185cf0862478a68cc30f077a3d5c3ac870b2d761a94440859b0a0230c47b1946724460e141c08cbd1a320c3c1de81d907c206649f891110b9e188421780992bdd3d5e3948f569f2f2a1406e8b8a9f0f07b47c0c84b2cc13dd645d839f080d11ee23d87629ec70c3c2cd82cd110230c47b149378ee224dc3ae4f63859a22042808fa89eaf1ccc3a48f5688f711ec241803523d93d5e33e87709ea74ecc29e4f19836235820d3c1a71b113c162e38ec18b9618f274bc34313293a1e75c8fbd0a263e3a73fd2db1f3939c6a278f7e9ccf40ac73190ad0d7242d2731c6b30d8a42ba400c1db100139864e280dd131539762c387eb2f0d395e2a287609ca709a42f882629a33429c74b902921461ae414a47bb89c2135c5c14343adf2269a187c7bb06860c3c65e969d0e16391456fc95d0f2a25e23ddc3430f76198444082751ca62b7c5b78a691a32397256fc34311021eec729858528de15a42b3866104ea32f433b8e570aa24aaca8b87190a8a2b7c118864d0d0a1e0c46487e11cbb2fd4bc68ba49caf227c2c289ef2d522e92729c343197a5a743858e450f76300a723c2e102a6566a3ddc343061e1e543308881197a5a7413a870b1c8a391c5c582ad18421eec5424e47861e0d0c65e969d0e163914a3785670e0e19843ca8e470aa2545c7248bc09c8f1c1c0b2950f13a22f047238e4f82ae3ac43aa8eb89c935dc45f24e47aee227a2722c4850996173a186c70706190d0e18783431c872574718c79712ed0d0e440830f068630c42cd85011c6238ee6008e338f22300a718d6af29ca384a1a1c30f0f2a1e5c616830f0f2e166c2808c312d5e539414a83429c5f1f749a44ce799ce3f222a0c59b1a190c3e2a0866111020c3a715cce51d11389e26a96f8861f31ac2cd830f18c2343270dc4dd17dd384e07d8e7f19cb33945344df58e2637d2707c03509053836174873707ca0ddc45b93a31beb0caca3a919c9a5701a42a3430f9a560c3a6f9c9552ce2241a6f8c3c9079624ca6f6c2310b9d36de33e8c32861f0c3c2a0866118d7166c2808ca31f690c3e2a0866118d60c3c08283b30a8236dca728cdf220a37ac1fd82b9144537ae1e783c914c931ae2a08661061e04141d9854118d637ac68983fb079e0f245248297147537ae18785411b6f43d441f87e1234a041453c4d558d260a7c33b8d549a030f3c1e58b8a861f0c3c3308540918b0ae4b1d430f8a820c44b5790f507660c3c2c283cf118a4d544438d01183d0c3e6108c2d17ca0f241874d9787920f2c5b14d9385720ab45c44d2ba1ea1502688c1551401176e2bf95f88a8334444ae85411a2225241d7952d0fbe1f84876883f110e22d44aa854d0e7e))) (q (ReplayFast.packedGroup 6 0x221c3f091bd0d0a48928e1c5a72386221a912c2d1186659cc377816502aa1d4477f4e6589fa477c0588e64a44332845184a39adb628e290fd0052e3240142cd91e389f63ed2104c0bd0cfa09a4133823123c608242e7521badb6295a8d1cca116454636b7c8be323460f741b9918c8c6718cc37a52139942289a8f9cca1146d47ae26b8d46a3d316142d288870fc24794b7c85fb144d47966508a34a36b46d44e550af9aae2a2a802c54d1f813a6e65089b284ef40ec13c82771d36597c8024e0f8c7613dc1688ffd2dea19bc92290af2e7a383c21251df994224aa8eed1c71c5134fe0588d3ea38f02c405c892ea3871f848cd51bda90e0e2498e51b5a30643a4b6d8b5aa35f2a14b3896db17ca43a45e051a3adb62efa8cdcca1160146362d3918d1109192e32583aaa31b30b454196db22aa0ba45df518396d259c45245179ad76040a8aec4d509ae23c28adc1af2621451e1b58fe4913f227c4ae4f579f2e25e2731c3c51ead391e4fb961c95771e5455d446d879e11b2312c7930c4913661e984d8856f0adc65cc10119710d361a692228d971b2c7314c1998325dba651c3b71c8d30c66188ca281fb0aac07e430187ba0c0210cc385043141961ea9064a2531e548c64deb879a37aa456c3c5115909d63308274a1cf019457545b98e5616e2066d58b01990c5e7ae822d07be0afcb2e83bd062d42be3209766a1330f34a92506582f25dea814c3eb2ec93fae1dc939a9f7f06ac9124ed987824b0a2cec58b2d79151e1d9970686870f2c1e68a46836f0f2c1e7894082073b641a181b71822151c081859d0f2a27ec61096af0e7e158453c8bd92d562eca081ced9068606dc608854716fe3efc53c85870796040c610970707620ebc59c866117653efe76c96af184216144fd909b0a8d040e53c89fb21ce1cfc59c8bd9054e040a76cc343099e06dc56c4d1180ca24a20dbc1b715c51ce62658738836f0d0c26a84d7036e151c6888065120625dc4768fbf079a153431d8e4f06822522688c34309aa06dc2a3854d1a2216743ca8ed91fd62a145c58c2d0c76393c5e0836d02ae3734baa8be502da1cdc61f946f215d3fae2a6872f0e7e42645418be306d605cc0aa97549db31534bb58a090ac218ec397873f13aa1d643b089e305c21c1c1b291289a2315341a184d50a8e41948a38aee8e730f0c81495110ace1dc433795130e7234c2453c79510eb229c4bc41b79fd6165c2a396af0a9a456c8ae87950f2e2e145008c270c76344472790e102ca2ee43f1836d06821f7476c81b7054e05b443a8b40a2bb5abc8ad854d13f62dfc61083b32aae16143128bb3183e18ec727515b87960f3c5c2502b876651a27f5c34309ae151cb578d011fd60194aed892b12f20ec42c28795231d3faeb57834309aa151c266902b0f2a2e2c61690af0c763faa815c54d09aa419481591478c76393c0b296cca0575abc6808b890766555c81596b1107d4196bb589c520ca19dc1678ffca0c30dac83050bd97ea42ee2678bee8a8f2fd41a184cf0a8e27bc5f7854d0c76393c0b291f0a11732845945029878654443b94e4f8e261c3461987590e66544a717c4d51801151e1a183fd980213545fa434387fa393c3ca8547068638bc52490bb139538be1fe8e4f0f2e151c1a18e2f2176290a717c2a1072e5cd439f89c9137a158471789ba9c9f151c1fe834316da26fc51e85871c9e2dd43c88b730b42221c3f090289c9f1cfc5ae83d302e64aca2a3c3fd0686151c3cb87951c9e422c72790bb1509422e3ca8a089c9f393c84590bb8b0e5ada845c587140e15842d088870fc254b44ea4e4f9c9e422a84cc63b0eb21c4485e4e4f87962a0c2b0816514a20db41a08e4f054e5a74518508b8e7e263c4c29735054215841cb89831c5f0594bb8815b0e0e3adc36d87708a8f2fd41fe89ef0a8e38bc60187910b0e3004839d0392d522ca43308ba4a05b32845974e2f8a8e27bc1eb873f256605cc5e5454786860ff44f78a670a8e4234537879114da168444387e1226d151e1a18a6713de151c52690b72d51151e0aa97350e5e1654389870d186647dc2b0856714da355c5168cbd216e3f74b9e85a10eb6151c44483651c5d0ff681683fd20e64262816c3fd16dd40a6650952d2059104e1d990e1035e549a1fec4130796268483983432052161c2d28885112243c442281eb21160a3c1fe81af2176451c7d250bbadf22bba845d07315e140a68458a848827268485d8413068641cc84685a5110a0a3c4439029228e45663f08cb11749451e4108c32a26f43cc330960e882741cc6014411882610442e050bb868629a2839d0bb226e161c83991471389452e09f8002a28f44dc2c385a51122211485d90a7228e439c4d95147a17644dc1458a06a26f0d0c52190bb0686451c89b873f2e6a158415083971f6a1b8c36d8f770ee20a9c3838a2b2ee228a28a3d0bb0686439c89bc73f13162a0c52f82af21b6210c41d85a6a23f27b48cc8bc8a1771cfc85d50f399622932873d69d197a42f63858e44a1770d0c85b89ef0b4a22148788bcb233229a285bc58714d142d615389b6a16708ac7ed50ad994232c4585502b87960fe41fd836b055e2f8c1888bbe868740acb5783430f2a2e2c81583430f2a5abc610902b06865abc3ca90ad215f0f2c5048b47054e01e41a0864f2d0d42b63cb87952156) (q (ReplayFast.packedGroup 6 0x24ba939d259220a0194209927102060f7c1df80cf080a527c10c862f2d3549c649787911259104e20994e5020548861e7966a8827104c8828c31220a104c2a05187a1da43c4a2d8ff302da461a909c4d7120547661f291d88827441403280cf0826519471480b911ed104e2c385a3220a01940678103110a221c44890f121da1f8442294b11c52471c3bf945b0e3205b42098587110a43c48cc88870fc2591c3fd92648c671a5c3195155a2aa1e543cb8a8aa2ab29b43c88a6ea20b040c88294e52426455453487951509455608194e522aa4884930926fa9ca161c9378b2f1816135481c526f8f222b4a910d4e5244249863ca879718594886a728587244238bc2d052218582161c442888721e21f848cc922119ba3b645e852218f2250dc5e780d504394556081926f22aa1e542c394e524c21f7c878919921be2f940b687370ff60594b5b84cf183615348f8515582065394601810324de4554164858724421f7c878919928b605b45e587370ff605940aa85a12176153475c5221a15a1c34619866f2a261a4c31885a1099a1bd28aac58729ca221444390f10fc24664b23902d0e6e516c0b687fb215944169098103220a455491092712dfe49d2938d60f225a49ca910c103242644148aa88932436040c909910522aa168c44387e12441498e44385a2a2ab161c93891550b462214443889121e21f844229262a2ab161c8aa8c77180145562c38885110e43c43f091992c8e0f9444387e1110a499465082e906ee455439f8b2ea4e3161c2d18885110e224487887e1108a498c2c3888521e2466444387e111260b2481696472a620ddc9325105820649bc882927124eb539490d8c77150549ce53690b718ed49c6b7f9105242629a276cc3771db14416909810329ca161c2d18885110e224487887e1108a498c2c3888521e246645e588870fc222141609139043a32c40768bab2eb64412937c275020549964488845110e1f8444290f1215a498e20990dea4c332849928b2ea4bf129442f978ea4bb1e445415259a962040a916c885110e43c43f09199196232845845213a8a6040a802c585058a0f7c86890050b4546f63f08b5ea00b221c3f091ae9ca722148788e0fa3322f8a695c885110e43c43f0919923452d7e6588ca114512d4e6588ca1162d28fe442888721e21f848cc8cb1173d0c5e055831690d313545414861826e04e401780d08efb02f472942778b0a57c43be410382065aec13b455f89aa135c49f42778abe2a9c2af8277020621a44e089cb1726135451f84a301722c1c165850f10c229224e0c791171121a6081855f237a21a44e58b5b138228fe28c894093830b44b6f943914922da44cac5872d5521a62af8869132a157c0328103237a033c0b28d3f02aa37e2434c585020646f42af8e0f10d20b44b6f9439147e270491c89ba947f161469585a1099e28fc5af81bd1b9a2d4a695c885110e43c43f09005246a484a4b2cca1099e59d2430c5870b425aa44428b5b21e243a4695455f82065aec4b2451989ae02c4251c15529464dac2af855d0fca1f8c430886d094648b428c496592ca2bc2928c065168d48b6327922ca497212c8cc4efb994202e49c9496584ee1e444b28c1f0206259477d91bd249649441ec8765122a2adc11583b515860b84923525180ca2a52925d4310205491e3f394f49df7259413b87911df62b9a920d23f0fd93bee4b2810313f621a48de82d128725b7c1ec87651df629745278a2f02ae0ed49a596609df721a48de858502aa3bec91a8dcd0fda2c3c91fc7e12ddd3bee168943917b127e626792b292cb259413b879115dd1f4e4fc81651df51c0e3e98702924f133c26b892692cb040c8de89a112ca48fc26b8916a47f25940328585209e48f63fc96a9124148ee26b88eca37b1c4c3868c3307025164a8986e723792596081877905a25b7ca1c88691ea6383c4b283d90eca26cc1158ca107721f7c41889d505c2278a707c54d1c1d46f6399875a92cb16144b284cf037a2f4c5398dcd175d25962c285a1110a221c87887e1237921a616883bf2d3a19dc3308ffd10d25a7438596910aca159c65e8661077e100cab98e630eaa08c429e973b12c948e626796c0a45f0f643b295cca45b1c1cb39522b99622c3a32ec5a3225a5bba13bc2770206489432e806504ee16144b595011671244e1de82cb28cd197632e8277244a040a32ec27716fe09dc91589130ef21972915c10304ee0b44b6f9229a87227ec53c967117b14896b5d8c20a43f0194495521b8b0a2a125acccb116b146d6583846116b546be5288cb1131545e690d89909353169c44387e1194226a4b6d8af88c97192c2474c9f9d02327c7dd500599422bea7a9c3bf0e2630cc33090d1070239961cf93b493f31c4c1c0875c92cb5a4497785670aca3d4c61f42778206487c802917904ee133426784d712ca0efcb6f82d128ce39944fc8a772ce22f5a732c2d12dbe0efca308c45290e1c6434286f50de618c4a89870d0e1605940de88bb1dfe0e7cb734277820645e4802921f04ee019406785a7110e1f842cd8e6484ef5b7c16891b504ee46bc50451c3a3e6198452b4277877e0b44a3396df0b4e221c3f0888521e20f64a438685237a5a74977875104ed46f62c28e9b244248d481c8b1ca36b0b44b6f91b50b4e16148e186610cee46f4b6089baa37b) (ReplayFast.packedGroup 6 0x2214878907303d2035480285fb196246d4162821d21d22c5a802cb93058a32c48748bc6985f590c6178c07151231dc2fd8885110e2d2c87887e1059646646588be921d22f0a51cd19917991a8608187d323861a84081964319da21a42cf888521da31b48c68a39200a28ea51ccced10d25bc451c846123d11a8608194530d4148d60f98607026148b607793fd03e148966368bcaa3872ff46768a688fa7040c3e99225238647765fe8c5723ba221a914c5b92a2547763f0908aa387477407783eb03b208b4b858bfd18ae221c3f08cb123862e928eec27523ba315c442888721e21f84b0796eb20594776a8691dca44b0b241ef922501de487c0f894af07364ff2912c2752c863fe490f85a3237b221c91691bca38719cc1e08d1b0d2533b61ed91888fa7040c2cd87d32dbe33b46038c57110e1f84912902c99db1f4cb6f859b2386315c442888721da1f846368ca1244a2c6457e90ad2b5e0ddc1e182e90e3237d46765225859e198433b8ffd02ca156cb6651c38fa65b7ca8691c323bb44dc2d151c38b360b3c3308677174e3ff40b2855b02a63bfa89bc8870fc229166508b428fa7590c3e98a2b243e477462b888723061f848398cb1238528ae5378b7520e6301a3e9d1370fa6315c442888721e243b43f096eb18da32c46508a4b0cc228aa3e9d13703461f4c535978517991f4e2cd82d1244a29141ec8155290e311434287192dea156c3e952258b46221444390f10fc248d46588ca11736198458f5137a43e489462b8885110e43c43f096eb226d489690f8a6b16e2168c4428887051e1f847bb8ca1059e2caa90fc2d12871477e3b0835d06b618c469e51dd97d259c4544515b8b0630aa839c3d723110ace7fe8633003219bca8985450e161d62081c2b3020627ea688c3cf07922f7a4d8c36d136116de1b58ac282070acc2db81031a221e54a728ae89a230acc2db8ae714f23444b578c20a0bf1e545744d11a14616da573c3b30b0e0f342d1946922b657ea2dbc5b705662fd250eccb1174519765fd8b270b0a19724d8c36b172d16de15989fb24b20acc08185b72d7626c4574970300ca16143c88b3f1862417a4d8d6bb0566308408185b724b20accb818c312e0616144d8806529fa2ce24d8cd1107725acc2d245b7a4b20acc4d885b70f222b9a4d8d6bb05662ba22dbc2b3143a040c15992591362307c61885b69fd325bca7a8b3e93630acc91282b302060f7c92c82c5136216143c890d114fa2edca1c96ab17b926c608182c5056648a22dbc5850b4a16dc443923f16711fe66588a4e88db4f642d34413936253f447542b3820611b415984d509ae104c3fc94e5252249dc4af4e2f89aa38bc453c79518591fe620982b308da040c4499291114e227a209c2b30826165c081923724b230c2159c46d08260acc3fc8fe92d5e413e82787970f2227d2827ca0f0f2a27ca7f4c46d05661fe4b5d8ec5940e26763c88a088ff3166c23682b30ff24a4403281030a02539493c80cf1c3a02cc93a47f98206104c2cb923700ca0acc23696bb0ff23b120ced387033a50e41bd899c8ff34abc2c287f89d8b49c482789788567040c44982b314120acc92c846d0f2a27ba159c10308264a447628fe920e64774449859707d6300c87c82b301aa1f3a8eec89312f141ce2368ec50b0a1e548394fe99d8a4a44032810311262d1c948806508da040c44989250b0a49ca762c1031d8a224c5784ec5a09e040c948806511262d1c9488065020616147fc923c9a330da4b50446d88da4a4491d8d189d370acc3804d1988265abc236929100ca3462727c655056a4a2268cca092f323a6a236c46d2d5e104a236c46d252221d47628413252211b495583b11a320ec426b895506d63fa268cc3cf0b0a135c188894906da51a2236cec52522393c236925123ba49441d8897b056a34628eec2b30e0230b2236ce4f1d8a4a442c283cf0b4a2244422929323ba0ec4113966b08da0dac4ab51dda5263b142c285a511222114727929100ca487c8ee90db05722a6a8eec0651639393e9488065019e5194948859b1f6a334427e863b0a9a393a762d2911d8a30c48ee929100ca033c762859b2e1d47767629291243e47744af929b0bf547769488065255e01942c285a5110e1f848ef4ec5a522019408191dd09ae4aac44f82c71ff2033c1df81650c5e56947688ec5047e3822955c4d7243d477694880650206033c95592b10b0a4772958d6b90b494aae03292ab165e4abe8e384a2a55701942c285a5110e1f845948ff9255202c49b552a999622482952d511065d4a6e2c28c02a527543c20952918826165c91b8102a51f0f2418f51a38fc2468a944c3b12baa0e3c77d51058bde17ccb394413882626824dbcca1136d142e28595649c1b0ecc6244413820653947068413220a019494480cf251602c494784a11c3e153453b528f88261e54534528b920e1e5447f52899c1a104c92c9283a4ba2892706c10329ca383293dc0cf2a9549e693c8b2f0f2e2d3293cc7950f222cb2706ce0d0b0e49ce26b87f8a4df2a6c3c88a9c9c1b104c8828065020649cc706926f24ef1e543cb897a9c1b019408180cf24ea49dc3868713078630cca898e0d0e66000493c86971c4a1dec43a527998661c34a8987330002161c70e86db1c4a1dec69585a0a4ef18bc0b28df8a4eb02e4492c9250f2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x247c6f94b57add643a45a8c71f0d5305e488442f58bc60b34b4e870b04ea1984a37856b0aca0f1433b82230dee4784ab986a90c1a0e8400782f48fa719dc33081652c86166c8738155059e3ff42ef855b0fa63be477184990b41247e8cc961718a122be2808c311f69180615b891e820f291c15a8a2681d318040748107020622bc675877707662d0c65087e1107e48545f048af95ce1ddc54046018206041c0748e910c011be601c88ae8c031a9c3008b5107de33ac40384010df2555c5ab4601878a09bc30081d907de166467580d3187610044288c670c2a055493494ad1db9180674b87a3194a18025a8cae715011a9e265946f2d3a159465e882d0e161e1c34a85ce8c032b9c54340e9820e180407484d70202166c68681010d1d180607484d702021a9c2c185a1110e1f845b886012c1e03a408086a709ae160c2d088870fc246241c488668c03166c074810116e21a9c26b81070c02040468641e999ca07a2300c3c50202337c300866116a12dc65b88101019e51925b8c101020e135c2cd93091a1903a6074810316e247727d2ccfb163131ae0bc817511f92dc687980e902062dc44b985830b46221c3f08ca125512dc6074810318d63e945b88bfc9f4b041c08183458b320fbc95f92531e0607641df96fd192a0a4c1a24c6b81d2041c0818c6b1f4a43ac5b8c58316e143ae5358c050b0e499463b4fa59f4a21245a84fa5974e3bfe0a98fa498d703a408381032d4631ac748c5830b460e2e443886b0fc20e2c4424c6b8f462d0c2fd8c2891130b44875873122d6550430c880f1a791f4e635888681d31f4c44490f3020e040c074894f2ce223fc0ec83ef0b32494c95f8d0f034a3452074c10701d228fe1f7840187821c4c6198cbd0cd6472a074c1070206068c77f80e9080228fcb628a5881d30b041f68e91045a0f04b47948d01d25d6c05e956d2be9100620084d518093bfe0d18bfd147e3bfa879d601020d3a5e26a8c289113040c4448e969dff2d748398a589d2f2ff42c185a322b2221a444d4510206041c74b83bd21e6222461d81650c5e3bfc3a3882d0cd61dc2444c889226f0d9464a50f39896041a874ccb114953a5e625897298d71f8487447d38fa60a5c08347d398d6040c3e98bfd0b06168c44387e11d2e160c2d188870fc22214878821d01aa03bc0f490f28fa71f4c635c107226e31ac6758b518b06168c44387e119622d42635c9130bc631aa89bc103226d2d46526907316a13a5e65889448717141c98e936b02aa0e2a444c5830b4622243ee88870fc23a5c65888fa9d2f41cc74b954ca26f25cc4898bfca1d332c45dd509b99622e9a830c23323b13d761b68bc090672c8c8538b68868f0fac916431f946e429c5244107868e041c0818833063e1dde2c1909a863f1ddc18f8be8906720cc61585831ce6168a18bc2e907ce0764aca822f0782444418b4833906630aa6f9ccb114ad2bce658894c9067160c2d188870fc232c45e04347820e37cc4198107068e2bcc62d88870fc25d4c38f8f5d19422c72802c3a507360caa7aec2e92ea61c641e183770e2651d419493650eb52bce1a38107020644dc62d4aa1829a06e21a3c833020e040c7ae83472ea61c7c4aa97530e3e0f3ca43868519da2bcc550822d0582511450b4af3aea61c7c62d8661110a43b4b7d8be2868f25cc3308585068e2bcc4214347a00a1354b1596f90d0a4184160971315ce0d1c1b58a60a0c341845b25005a0c22f9a7aec833020e316c739c8870fc25c5c0dc4af3907631dc5794df38f5a5632419c107157216141b683cf075e51a2083c1071066300a617c86d29cd2dc62d18887148b1f848564a2b80a23002237cbcb03731c4c2374107837220cc08349a982f205d453241078a32040c4b98c570b06221444387e110d6328449781071a8e128c2838155263a0e2e28b838b1ce5041e62b88870fc232c44a682cd13520f8408349a9a1d237ca0abc157259920ce0dc86a70b0a168c40fc8870fef21ac3f0850702aa4dac41984970a2d1a9e08186a68fa70dec7ae46a792e6439c40f46a1910a43b49124461a55a2212200ca6b2de62f3218bc3770e261c54a3a8cf503364e8a0dcc31708c206e460185830b46221c3f08cb107c21004a4f8b5288030f841de82cb08020e045e041b988c20c5c3e981b90b06168c44290ed18da2f2c2c185a3110a43b460096fb16de03bc2fd821d165106e61f085830206168c442888921da1f7463686a717c61fdc16280ef03e21a840b68fed1a1e03440988071037248b41b296d08fef160c2d1888521da5bec6368b628d4f1a9c1f096f10b06168c44290ed2df61354489949f13511a9e2c185a3110e1f846508913168911860818c2b062e07643e981030b0a118460284d50bf61694b7c8b2b110e2dc416087e107d603bc0f8822d19620a643fb8ba688c30c5c3e981030b0a118461484d518ee5be444387e1170e2914350c2c507c208b491644618b0a30a426a96f918ee221c3f081d90bf632c423082c503e243a43538b1288c32d5c2308b02862f1f4c08196430d4230bc2d18317110a221c5378a2b21e21f840f49671205a035410e8bd0862f590c80281a3062e299451fc1791e350c5e2d188870fc246248398d2b147e0e248c1831703c54016b2185a3110e1f848028a8b23e6135416590e922f140162d188870fc2) (q (ReplayFast.packedGroup 6 0x1f842ce86048c673ff4319856d245118166508b468b3b040c07481e9109e160c3024417820603a40f487950b3a2bd45428417168d167608180e903d2167426787950cee5a743e980a38cc21c1c05182cf1ffa306a2cec1032c8603a40f487950fee201c2ce85a1225a47ca403d64320722d2a3fbc1032c8603a40f486058f2e1e54855452587620f2c99944179942212cb1f439186da5a821a2c36b2d4907a61a281030a4a105c1a281e90206301459685830721105e1a28103082e149626a8524828f201c1f780d31876494c30295a1028e4442292c65f17f9105e1a2837303d2040c6028583082e0fbc2008ba9092b0ff4b5444178b06302c3b2850702aa1fdc44385a11a324dac24d8495082d0e4665087e1110e0e4228cc7df071721c465d434582060e2c1b981e9068a128c287c0d3187618542cc83bf07c207646758401105a201c9348231222259ccac095d08947143c1a2438b820603a40f4837307162bbc3c884d5296e128c2c18af28947215c05c84a2871707a41b9850f21ce160c28c84d50715146628790e70b060f8428c83810e2630cc868825b065a053448d84d70b42221c3f092ec8a3314642c1897b12961d944fc8cb087230ff42d04389852a24fa1b9c1e907220dcc081838914da2d4c535438983d2040c60084d50b0e258c2c385a12d5222145d390f1052e28e21b9c10306e60e2426a865f15010e264398a8686e7161c1c4817506e6135448743738712161c081837314ca020470787ed0fc22f8c1e9852523ee159425f975094cb161c2d080811ca50e26081837307c60e2426a8081293e2992040c3bf277247448b585650e220204a6443898b0e2d2465087e1110e3a5c2d0437387c60dcc439838896a7135432f487390d2197e2c1838a87132a1c26a840114a61e8cb544373992a0d94439817506e6135495983891fc90dce4398c9507c60dcc20095770cbd0dce0ba85870b424acc44383d707a61f845f1837328a22d62532c5870b425aa44428b9b21e25042439cc4b21cd207e8b5926d1a82316232fc58309aa383c3f687e10a4b13546588bbe8723040c07481e92c86149432f881f09aa21cc5458b4d19421f7c3f190f110da31441c896e290e713543b28c2f1a32479240fc81f0b42221c3f0902d23e60efca318d2a8cbf590c42b8e972071149608180e903d2590c32f84d510b62d4c8aa8a8b2aee299428387f702f21c7c439852496a7040c07481e90cbe040c07484d510b630bc57b4a8982a64f5a32fd6430cbe0e2e1c585a094cb298c3c88a6492c705d4487c5a12566221c1c496b08cbf590c3e295770b422214878865f28222a1c3c88a888cbf2f9c3c88be885eb0eeca3141e983d20bd432f8c3b0e3231540818ceb0ac22ff45b78ba512c62f2a2eac7110ba9197eb6f868e83d30bd442481030cbe243c5758583113e168444290f114d207a44ae49a989ae3972487c2f50cbe040c5759309192a52c41b285610b062d4c48784d7135224ea487c583121e16825a9c583121e484c2d04889932a2f2a32fc2f50ac2040c44482f52d462d4c424865e994b05e40ba8a5896a729ac5e6909b0b0e492a4b1c17912c5222617a81030b36222417483e90e62353c1bb880f0ab6477a4d4c17507ae31449e687ed0fc2054c6508b10921f221c3f0888521e2466cae991ae91132224398880f17fa197e5348ba52d4e2dba17ac2f50206197c487950d13522d4c3d58c030eca1fdc43988870b4232946508d198fbe1f8c43696e2994b346458c4b539352040c17a865f121e543485687e1110e16843f1886d0fbe5b8c3b28ad49353040c17a865f17fa243ea5b96df019e26a42c1890f123a135c579490f994a2d4c26b87f710e6243c68cc71f02f232ea652d43906f60a9416381650eca2d4c26b862f121a242c48483d9045602e4633c1e51bfd2d4e2c2881f903e16824d4d6df020614644b9465f85ea040cb21865f18062ff44d48b5314b2583c5b8c71f02f21f7c5afc87122112d4e1ed96eb0fda1f84b238a458e3e5d424d4c7650f5626a4b078a4d13f31f8c3f481532d5221b465249a98f565bac52287ec8f570f0c3898c3306ee0ba49da465f877e040cb2187ab13f2471c06794b128c6068c70589a90cbd27e608196430f56487cb4c8b5f13f247cc5328a570fc605e43ee8d1893f32d4c4fc87ec96bf590c5448be92d562f0a3d5c3bf02062dc4a5894630346197c5af949f0e260e04381ce651865197e067897309ae1e1432f8e0b1c3a1c0c52d94350f552dc6081921f2d322dc45afcc2f16bd1f663ec8d1896bf1d945af91bd0fc61fa42d0886d0a0e05546334ca58a0e319ea738562985f5bac3fb87ec96e3288490f8b71243e32843ef90f128222f825b8cb13132a2c7a5a9ccfb17c92bce2d0888713f31f845a942f593f2040c33b866105ea54345798b710b42221c3f087f719b92dc644f82cf1ffa42ea5abc7e119612bce8738ba7059e3ff485d96a885eb5a7438386610206143c17a90e7099a160c2d0881f0145055e3ef87e3185e20d2051c0a309ae5dfc4a640a38b06168444387e115e6055c05149f982061f4cb4e82750cc21c1c33b891f16ae27e45d596a716e92d5ebbf8a4c93f305d41ed96eb13f24acc3f684cd09ae1f8466d863b0dee0b3c4ae491f84ea1984b2185e305ea13342d08885110e43c443887e116ae) (ReplayFast.packedGroup 6 0x57c00b477d8e620fb4160822d2f4e0d74681839905de1df234dc81d0aca53643c5869b105929969dc873122d60df42b685650d3a1a6c2dc85cf0e22572c3b74a398aa21c3438983830ae236da3b4c5670cd619f43b4882d0e0928761b395aa93f3575c6504205840a005a173c2e70011271e4e390b513e5271e15782ab135d26f64de871f138d07162be81c493630f3c3ef87e1051e44ea400c801086518a634a8628932b1c7c9974963854e264a48fc0b926fa3282148c2a706ce0b84148491385824472487c90f0d7a563a487cf730d9e3f120e2d455038922a6153809e90f30d9caad852488c311847144875a7c609aa400d7410a451fe611683e511511c8624792c68d53056c4e745238c2e44fc14e4495892a26fc64588e0892b0abc15888e688c302c405c88de83d315242da408186e203a40518103010207a43bb8461092a0fbc61d87190a461e5c1d9834517b9148e5e481790d522e8c2008b27197621e4b77449581460dc404081e9020603a423087770346214478884950f2e0ecc8a38bdc892b028c08183710eee03a423088510b06166c5e48a67223e0f4c3f687ef0ab64acc3f0886b0fba1ebc21e850702aa5d44291851726d631840da8721004e46fa230d3b90b0233ac3bb8297092a1e5c53e8461176d125624a8ba28eef2fdc3cb8c2288c359b4b5483cd07f907a604080e90146040c23087f90ac230ec38c8c550d4e07a43ef887124a605b465d8bf717b62e045da8b3b054e2102354ccb10fc61f7412f83911791118607480a302061fe40d18c1d10a215840b281551d39020607487770b325bf42308081077e0f8c051810319d61aa4287919510ea1c4c619838121a231fc2f88d39065a20040b1800d00163fb497184ba90eb160c0f487e1110e30c42d0487392a613845ee477781d2020464a83e30146040c1bd81a310e6160ca4f877690e7439c4b98a7b17b6033c3c281731c15118607484610bab17543fa446181d2028c0818aeb192a0d942b08a7902ea11845d9408181d2028c08184a32d46020457285832c021dde4288ac302aa097c52783d3226e4f32040c913010111865448cb086e3118407488730b060dc40bc8c3b0e32315c5af888486e321cc24e837101461ddc5e44873893a0dc4051810317b64a3c5fb4461893a0dc40518103034621cc230449d893a5804074449d86e2028c081849d01d221d4051890f0206059448f8c57110e1f840f486a70a1d247e4b990e702aa1e140678e08921f0dc407480a3020621d4251849d921e160ca9d8b9717460ecc4d8849c921f2f6c5da8d1717ed21d61b881030346028c4398bdb14f626545da48739e3621460bc817514b9212e3dd89388ff316ec074437181d233ac07482970146040ca18846118ae221444390f10fc232c41b8446197ee2b9c53d4371974658fc3fc425f876e0da47f240e98146308407480a304be11841b880a3020630745ec83d50e3e31121b8c0a301d2097c23083708cbb028c5fa44618f2a3f621b8c6a904be028c1b883e708c20f0c1748377062e19746fa96972ea511860518c57110e22443f08845143a30dc5d9437186e206e40a68ced18ae4c44533437199da299c1b88a4e84bf040c05180e908c250c460e825f0f22315c442888721da1f8463696fb16c232c4b778b970bf22c6a12fcbdd02f20f5438f825f296e2eda230c0e90146040ca18884b08c21e4453e8bdd07b62912230c0a319da315c2308a5c9097161453d8c2317b61e44a7b9198904b138448042cda4825baa074c0e90146417c16648078cc21eaa166c103014603a43bb90a3184903a6354858301d2028c16694b717f619843d58b2717922dc4b7742cd8d5203a40518acf2dbe028c57480a3100e0b343ef8825156e419456142cd82ca32c40f48b97059a5a740aa871f01361d243aa8efc900f1d940b283bf0146178c1bd9439019e548c1528aa707b22adc0a98915152a02bc1158c668fb7254c0578b1a8fa708cc00b46a9814618ce0818ae481d3028c31980e90cbe299a074c63301d2028c0ba86610f56197c5e4850717f60f4c38f87da8cbf30cc38983c30cc20e04732949e8c6703a4051863314ce29fc3fc8a4f0fbe2094a18906514b918ce05180e90206590c3198bfb177250c40a98dcd17bd18ce1ed96eb2cda1fb45d187e1123e07a6b77922a81d3040cb2180a317ee29ec0aa943117b650446e687ed176a1f8433096ef1675028e08180e903d2028c31987970cbe30ec38c87d319d64c942c187df10e21aa45f147f796ce01e459047d381d2040c0f480a30ffd197e0f480a301d21e5c08186331852197c3e9829710d22f8c1d98175228d1f4e32f8869082e2efa319c3f30f8a160c1f98e2f2d6d16761b683af07ed028e05181e9020616ec2b088490b3a160c35386330fea18dc33796b7099a1bdc6cb82a506822c4463a8b988c6718cc65087df0fc643c43ee963f14be29440bc83908c672c4451896a7160116762b081650b760fcc0aa88510b39181615383408b3b0e1c7584417879a59b2051c0a30b3a133c266810301d207a420b884f0f2a21d43028c1b0fc61f843ee883f0c661eac5f2815506d6350a319cb471eba2f042928391171605b40bc83eb01de0b245f2863303f1028e2ce84cf020603a40f4884f0f2a19dc051969c8b3b040c07481e9109e160c3ca85a1110e))) (q (ReplayFast.packedGroup 6 0x7ec4a4866121ea28fc1d9927721ce160c48d860b0c4a351a0fdc0f921ce07ec5aa85830cc243d418b8a3f0f76594c39e965316ce2e4c38f8795188507ee873858307961cf487381fb177e160c44086a706221e541258bb886230ab41e5868c83f7439c33090f5062e28fc0fd8583184e092e26b9675234907ee1d982ad0f2a58ec1838d13278a21ca07cc0f907e60c443558601092a24ec3cb81fb1242429c41e884321da20ecb7d894d2d5e237a0fdc3830e260f0c1e5879707665e441fd814d107a20fc196832b21da1f8440881fb05da5becb0f824b01a630ec619872d0c8217c42e7424b925e471c115897117ba092a24ac31101f212545aa84e107e61aac30082d90f2e166c28283b32c7623a2282c71307860e0c28248e9960e34048a2450581a64c2c6199031253234cc282449587961e5c39e914500a2160c57596af168d0c4607c8311092a24fc49887ab0ac215dc6f8893312822bac38f87951889125618880f912921c4c1e1838307960fcc24a8601125a08ac474930b186618ac4b748e9876649dc4bd93cf2f221d9441e814d19e620c224ac3b30e260e0c1f987ab0ac2479c2bb938d18662bac32784950f2a249403c8970892b0f2c1f98495054e5864afb8923124e208638f8c42862303e4410831116a919c63ca867086230c4457585830e2a2c14a7a87e1110e47dc2bf87bb0b411c562c1871307060fcc3d5856123ce4e346198b770c9e1c543ca823d170a2df4057882a8e2b594c2c183b3228a464463f871515f50c462bb96af06222c145c996532f2d208607c882115f21e544748aeb177e2f042658b110b0653d43f08bb3110e135c2d04b4f9076315a57cd0e31621208641091f70afe033c619864f0f2a1c4c1c182ad07e62be45758583169e31fc2b082d9167e02c470a4c7f969a2d049c684d7238e20ac59b4b4f84563faa57ccc330c9e47dc2bf879507e615dcb579279137701e461348218766438c68988431076208446fcc5715d520862bb8b448e7b1e5c1d993548e2b31b438f88c915761f84089961e8ab70f041c181d907ce0ba4b4f8715222233d224ac583231d03e62ad89c50ab603e435584950e7a238c87a88eb22ba5be451f88f28e7b12542ad873d07de10044ea473d8ab603e40288a08892b03e435583f30ab612543cb8d088ab7156c49d80f90f2e0dc444082af0f2e1aac39e455b904203e42ad8b5490430f2c07c82b90f2e156c02888e915d61a362c197a28ab71e5c3c140f981f2281c2ad87950b821a3c4ee45c18ac219848f38c33139626e43158a008ab7156c47088e30cc2479c61988df0b8223ac32792888ab7156c4dd82ad07961a348e289d28d1b22048a289aa8ab719848f38c332bba208426b962681f303e42ad868d0f2a33ac5e388c7a40203a2346c0f90ab60dc45df857f06ee0ba438990f52901156e1f3859b19d6020433a91e70afe469c3b783992a1e156c3ca8bc08ab73f043aa87470ea2156c1ae835b09d2465c03488c70dd903e607c89770102479c346879519a103e607c8bbf13a347dc2bf80808f0748041b840f98f0603e40408679169e22041e4914515f103e607c87838f2a19e4346c081099619d42bf816513a21dbc8f881550eaa3ac233cd1e7010103e6156808123ce03e4448884521b6429c4408b0881f302048f3975d18ae2bac87385970cea15fc0b291a71d860e5c0de90f9257e13a407c93e923fa12322e0c2ad26a5163627880c50cf254a48e442e5806e00c4098419f83b20fbc0698c3b1e06067c92942e38b1a1d941eb822b076a32843ef90f121da20c4a2d943705be0b94171816d06ba1c643c1868d0d1609e42e04c7589ee50ca633c4f72c5922b60c3955090ef36b46d8844b1b5121961cc8f408de7003c00581a88527049c781419f8526067a340c00d001656ea09bc00d2aa5022e0458864810b0f14062868112260b3c8e48cab09e208bc9b4813b026e4f2c04280fe8b13162443b940882434bec160822d0cee22b4b4e946f0e1e15a4349864d0dde1bcca88861302420a7262cc3b30c4921d6b03887487ef0ecc1fb4c51ac7e57cc3f64b51aa0e062423a480d877220f441f90f10fc250dca2d961f03c2013c05a80ad101916262c48b509897060438f8c52923f0f0cb1492a4901f203c30e829c8caf0df411244cb8afe19d43b7870b234e0e5caa284cb10064d7c2e745238a4610da2e0c22b076a3bec48f94370cae07f407080df0b811f6683281790fb130be331866f2a2615142854459859215fc33a84f12a8a11643b74be98c9e52e2381c381077e527c389870297bb193c00e419586fa06525cbc2d5026d2dc67a78e371e950c961e483b106492d7e61d80d30e4e49acad043f787ee57cc41f4b599fba1d6a5a9d14304952cee0ac8002901b05444064829ad2607aa34ec3ed2a8a1a7473b83991052340c11a85ce90531c2c8b0469d8b921a7441445db8cf6176a32dc37507ce196a2a7c08f0a9d106620c9506872747dc2b29236849f0b7c1c983c3049e1dc2407c4cb101e537c2b2816a95eb0f9c1124739890a1ce21a3c2c1045a0d1a579c5590eb900264178008832b065449b4a89831e24de2a881d48ae30f142b846438c86461a1a3d711068d20b604180168ae315442b889368d370fb434d481d8a8630fcb9e8774828f0f140ec8146810f023c043415d82ba) (q (ReplayFast.packedGroup 6 0x40c1c187910f2e1c4c51c847d165e355c7ec498d8e2611f249ec371141520464088aea90cf0dc44c6481190222bba425c3b32f225b0c1fd814d182220f404790f1294a074a408c78301f22044900884b0b0e040c1c1871308fa0ecc145862509aa3082412c5a518ee2092425c82b02060e0c15783cb0e2611f490d96389057135453c48118f0648041fe810307061c4c23e90108f6b13843da480d86e227c2282c3b30a091fde3fb82af054e28d23fbca6d055628b205bd769120500261d983cd0b0e31dc26a8885110e2244af490f10fc2211486f8cfb2c3e0fe4027817d06de027405b80088f07077c5aa4115811e04520efc78303be226438145f789ba16822afc55f1095077e3c180f903be1fdc2fb467b879a161c33d480399a655623fbc3830cc21da43fb881116e61e445ba47f794262dbc87a866117120f342c381010fee19ee442888721e21f8486f81ed0cf643823fbcc7716fd1da638991f7080230cc65e8565073e19ac3b488030eb618343c3475f8c76319a2fbc0f90f06290c2fb81de8cf7587c0ac914a8bef161c1c183c30e2617dc3b98c330afe193c33d8561271a08f43fb87950ebd1fde5b6871516d519ee619864f07861c4c3b9857f070619ec3cb8811160a2e0c14b847d19421fdcaeb8b8c8cf70f0c38987730afe0e0c57e8b7316da1e446508b750fbe0a5c23e90f12bc517de38983c30b0e0e0c33d93ab0aee1eac2b0938d1866193cb1e85f70ebe457caa78afb2c162d823afcb07170a2df438ac0b90e03133c41545f797022e3c58185f716c919ee08081ab16de1c0438a880d0cf603344338b0517062d9c5c985f7817217da066c5510e260f0c1c182e92e921cdc9709475065203343af48678766161c4338aff15f62c1c6248c7690cf0f34b6a8e4f107a2e140bd8b608cf71c4c1e1801d0cf619a4433488d829a5e4238ac3cd18ae39cc38a480d879a2e3c5c68b032daa20f40bd880c90cf0f341c185510e1a15143af85cf0c224b940b690df21e220f41d983fb155a0ad45464701879a1c4c1c19201052e11f4380871598ae57ec448818116ed1c065c68b031c9e2e0223ec5511119077e380878301f2198423e90e70b060f041c1871321ea077c3b88cbd0c9e19ac38a879717111c5649a8b7316da31843c880b110562dd45b5880315e5077e485810521ea439c49a8b6d18ae02c4442888721e21f8449e8aa103bd11f651e88f921ea19841d98a41148e219c896847c8e031e0c07c87010b0e2cec64583830e261584619938d0c9e1c5457cc9350f2a250238ac57715d6479c355871515f1322e8f380cf1c5234fc5b6810512712cee30082d923ee15fc0678e151a7e2bfc05789388e0328f447c95eb144e19c452485612402291c52087970e0124f68738cfb00ca24f40828b5c82f7161c878944f21be07b4b22910f02f62cea5bbc84516ed31feb3480808f072d5463f878313a2322c32f89c899170e043c88c95139531fe3c189d1137e1e5c3ca85c113911e0e3c189c496ef2ddc5ae4bdd8302490a5bbcb672daa2bea0afc51f000103e607c94b702be2d5207cc15f01f22dba474c59903b223a25afc9db01462eda5a9c4e11cea313a459c4d71165199e0ec8d070462199a5a8d50116212d365e096f9177d2b5e5df8791178128fe2708bbe945727743c889da82bf057c55c4a09a7d22b5a4ffc4d7136f160c499d67529e915362a68e5690c7252426e8bae8f1f16f4940878e90bb1384627415f89d6057a40ac4db17dd196eb5985a284ef26dc4ff415f81f2282440a8a3f02be300a127d6fb18da2f3a0afc15f049e196c3528bcb17fa300438f87910d1209dc86784db0ab22fba127cc030cc20f643b2838316521c4c8f38c33077208ac9c68bf50c9e2fbc85e80b9049d20565048a3f01f220546018a2b12b9205607c8932849f103c252885d10c620c440a824e95f3230c2d088870fc2217ca7a8b2722fe2c92499c66112ba2ca4619822b055224ca51fc3e12989282607c94b723ee15fc07489ee9367543c5fe49338c9e3faa498c71f09aa2aea474c57f16bd231e3cb968481f32ae407c8aa890231e5c3ca8b928c8332844da45058b0a189207cc0f909d728fc2b083c30e261dc4069930b09d503e607c864124c21414320881121ea21cc0af90f507960ecc61682af07f6210c41d8c211856160c63b487387960dc40818a01141a283c26a858307660abc8c848118c8216141d9862515dd1906330850587e6141432088110f2e1e5493c91f718660ec4153822b0afe193c77d8c26902321cc1d9815f1022231c5a68b41169613542c1860a918f5d7c8538c25169e210a408c3830e260f0c1e5801d168e193c153822b214e5e4441f814d10222d4a439c585076618945a285850f770ecc1e582a7231d190632083c3234e1e54619864f168e01e461046418a0a479c38983831fae4e34b0d8f990c82499c59c464187960a9c28997908a0b0fcc28287950c82231c82746418786469c04085c08a0b14141e58b470c822822282c5050b0a0ecc31283cb168a281c320c2a720fd14168f383710a09057e2a88b5102be2d440c78089039d14164d9975f13f51256a7d91a4862f55f425d431185b218047bb424b89c2135c4ff41fb9076168207cc0f921ce07ec12589310cc243d418b8a3f127237c449992771282157c410424b81f2) (ReplayFast.packedGroup 6 0x13c173454189ee1dda1bfc37f2a450c8e6f583fa8007516c0019436864302c40578a2e8627060484c428985d206440ae826d83ba41820dfc2f70242150410b838303e2062c1f581d9037e075c0ae823304da34920dfc2f70242150410b838303e20fac07781d9035615640df8d051b2a3e9c191875105121f347e4421783e2062c0c292370ade5c4407783eb0112440c10b87d285133a24080826f06420c4c64383ab278604c40998e2905121d448a6809d1fa632a46718fa686473b0c7eb832d190e144c7cc426d864609b22a0d2010e260bdc09083830a8230c49c695ec8a831c4c17b81210706166c2a0938d192511868168bfa8653315c28392ce834b02c43ed412184ee0ca44e8824b034a17e409087fa834b0ca417b827704960b0476c832905ee09dc13a832905ee09dc12582c1045a4c0c23089d1034a1a6c081880d10422044439869f0302457c92184d5141d20864068989131e26444c3898509aa0f3c410480d8206590c43389fd101a279449e8a0d1c1a31da125c24b13a20ca417b827728a219843fdd1d7209d1a7e00489e688c30ca417b945104ed0ca617b8277065221242308329134a020408181a505ee09dc7fc87ab0c821a7c5b08795140226e44fc89e88d3f28343ca89f08c8326443ca898688c30ca417b82771092269419480810206069417b82771ff211844c889f5141a0f34afd81810f5627a2230c9a502060694b2185a3110e1f8444290ed01020bdc13b86410d3e0f6cafd877f02da1c643fd8811194211824d2d1e70651264e17b8ff904ed0ca617b827729a60ca49008081140e2636040879713dd20461b8810316aa2042194d20106e226940d282f704ee534c9008371131a264c38983c3138e0ba41bb8d2f05ee09dc0d294d32402264c1b8898d138e0ba438983c306ee0ca42f88c32938f0dc408181a31e3606044f0800913bd26364c48987131e393c4bf487390e627c23d1c7ed0fc258da320c1030c82263234fc989194225fa2edc5830f45104e927829c8803170c2e285da8727437434f432fa37657220d2c2f704ee069413a920105ee09dc0d285f908260fac200820e834b0bdc13b83930349083e074904e834b480408182f704ee271c07980f1034a0fac1e187130f561dcc61985650cde07d47f6919d1a52083c19741a595fa0bdc13b89c72402020408180f301aa104c0d2904e95fb0bdca748276938f0bdc13b83eb2d5a43e24d6c58522b5264e1b88103131a282c4068e4f1369104e17b82770726092e90082f704ee092c13a810315d6160c1b88412849748041b8859b0496343246ec4472125140e2cd850318323ed2452c751065921763628a9a8e2f06bc78c4461935a31b44dc44138e2e033c23084128fa71f4c9f94717914a23b2125d15d049623aa0d2c2f704ee0fac0ec9253034a1c5a3c7d2490f1e1acc35c90be8f1f431436290c08e2f269446e885d132508d627882c9078619d49d587170e1e1a4c11a97330de2184ca88478981de0fac0ec82c1045a0f04b8980c51a36418a370c06b0f1d19e61c08afc84ef19e413b469593ce1e444f4467998661c4c1c083bb293e026c1cf963128ea45ca2e0c5c70b861d0a1f1ce6111d90a3e1f190d11a5a0e043c486910d2a1b8469385ce84ef09dc33c89c7051e1e542e0428f938e19e413b80cd0f062db41e586610f56170462b8b6b051e22125b6c783138e19e413b80cd01f2315c4488845214e19844bf4b61a3ce19843d589ed135e53845b049c78cf227ba439c9df22be27d233cc67904ef09dc066858301f2271c439904f11020a5cbb585a1110a43c45b08797140d2d864c38cfb13bd21ce57780f90f06033413b89c713de160c5b090f518b221ca5b0c98b055e0f2c14b8b6a938f09dc87a808084ef03342c1878301f209dc5b083d713a2271c82797a3209e27cc7ba89f496d7160cafd81812f46277a5b0c58313a226444c38c59131d2d564f0915f140109de1e180cd0b06146c3c180f924021c4c14b80810ee2068c3278b5507ae2d840f58f1b0fda1f8413b879713da355c4d74b61830227844d68d5713cd2d564c4898700f225fa1b9c0811405033607c80cd0ae22d5487382cb06e60dfc04d437387e62d84248837314052d86900898c96ab1c0c0664b498e0225a259dd4ff19412c0e7138d57125d2bfe0b6854e95fb026c165870295e725bc3c889709473161c78387ed0fc253d47f48051168115c6066857114712a86b34810294734804081457186fe1c4c2b8870293774e9c2e7482d811220b2386c70d15091f9eba381d48ccb18c4332470d8d122a0a066c78301f203343f38bfd0e1a26ec1e583c30e2619842b087710c9e01e45a583b30f2a5c1a4ddc3c30e2619843b8862b14651c3638687e71839263604089fc8e2b0e0c1e187130cc21dc49c68b2b0c9e1c545f8481186e227f23f3c70d019a15dc08147c5aebe24aa3bbc63b0ab2023cb1687611eb6074a386d1e70199151e2c385a31122211485383d70a8e2d1a0f1d0a7146103363c180f910222a8406687c5180a480461987770c9e01e45a487690706020450540cda402040c4c683d70aa20e0c38683c30e2647dc6198a39019a11f43b1856b0c9e431c1f892790bca173c115864507560b7c0f187951375078e5fc8c0b01721d941dc87e703c526361c1898d22a92a863cb8bfd2402)))) (q (q (ReplayFast.packedGroup 6 0x35c07787e1110e237a10bc0bf15e2085c112d52d0fc2221c62d421781ae11e40c5c671162103bea96894d29ea2c5a05fc0bf12325b1c07c952d0fc220fc6a9968d110e315c0778bfc82af0f9c11240fd98da439445a40bf817e03e4a9687e1107e221c07e818b1232055a0c5cc5701f2085c07790ff0b02168a07ec0bf123203e4a9687e1110e20fc0c580fd042f543c07c88b518b620ca0f8c08908e9062e07c952d0fc2221c4d685a281df22d45b290a7163d02fe48c81f1030a062c9ae89ad2e2203bc10b80d7017e055c2eb84610b9a54b43f0883f116a2f82230cc5708c2221c1e783c92345175e6888461184a2ed45ed815b2f3911861d98c57231e221c15287e12c4604c205fc9ad01ae02fc0998131099a0a942d28461110e58e43f083cf079254b45cf45cd81ae2eea0abc1571806175c4d980d70b9a2fd45948b350eca2f2c8598b6e8baf4d745fe45cd81f24d745d341578b9a035c5d2815b0eca141c2c185d717ea2ca40ab944a8baf167c4438bf516521f84a2545cd8a0e160c28d80d717f62cbc5d5944b02b61f7c3f187e110da221c2e6859f112e124c5f988350ab2354223cc0d7129108960c681d5044a022417784788ad70bbc23a44bf897e32ea237c58317f903f607e84f10cea15ac87f847108dd1736a8c8c068ad703f407c8b6f15aa15ac5948bcb17fa48bc943456baa0a0e5c8d340fda53615aca8480d516de300c1ec8fd10f02233440c8b2901fa30022b5d29b01f22dbc2b595072a0a03541e38c031fa21e0446488cd103217322b5cc0316de4a6c12788c9119a233c3f08819107647bc055856b01aa1736594922f01fa2f3a2b5cb97099a167a127d29b049e32fc614446fa24e02fc17783e70cad11864d6837f95aa0dfc442859e86ff43b41bf43c398da2ff21bfd22517f906e63ad92990f0d035e381837f03720bdc06b80cd0b0603e40ef92010b46221c44887e1108a429cb08437f85ee035c0ef81b901f20dfcb008a2d079603342c185610fee5e8a1bfc1b905ee035c06680f903be28dc1bf8a2d18ae224442281e286ff0dfc0dc82f701ae03e40ef812127aa3dd451a437f85ee035c0ef81b901f20dfc51683cb2bd61a34066437f83720bdc06b80f911ee0dfcb008a3686ff06e417b81210706035c07c81df00a228d4ad7871908010b9e1eb95fb02fa54fc06f876505ce56ba0dcc2f701ae03340ef870303720f5c2c195fb0b46060444388910fc221148539637029a11ba0dcc2f701ae077c1eb812107060334afd81810372158420087ab0e3256bc59141b9a4020bdc06b80cd0b06168c44387e1110a43c40ef83d72bf60604381812103560dfc14b81b9029a43845968f7508c10dfe28d8b1b1642002434f4301a3ee15ac2b2920118661c4c3ae876301c64a648c083010dce3d4a180d0c70d06173432283010e850b9e38d82e68647582c4a9429fac2a07320e9cbd107a60604afd4151910a43c467d8bca81af054406b87cc837f31dc59c40d78b0e054417b812101ae0e0c2bb87ab0ac2100438c85a3110a43c4876877f169633ec59140d78b0e05440df82f70242168c4428887112243c43f0884507061c4c3ed83b101ae0ecca7c90df21c20c8c06a816d029a0a94b459005073e558c14f8299164618649278cfb03a615445a540d785ee04841d887db0b0e168c443885f110a43c40a8837f07862c645918b21163e448c619920107b63114a43945b286e05f449181a50c9e2c6c38d871d0d0e05fc27080d7082212921e1c38321e233ec5a58b2b289e448c90080cf12e61e14726437f85ee04841d887db0b0e168c442815106fe2cbc58c82f7024215441c185870b4639c4442437f8aa2448c8fb9201019e159c2b28e6d18f60b7e8e38b4082a30b7c0df815106fe06fc17b8121070615dc8f385610802590c38c85a32ea6221cb058a7e86ff0bdc090837f0786469c53390b716750b7e0df815105be48045118e4f14f10b7e9008151037e1f6c16f8a6d211a17ec53342df85ee52740904235856a17e20a8c15105ee048416f83830aee1eac8f3856108021c6408285870b4653e4ba98885110e035487887e1194208d467d8c24898f04142c3867b0b4508d64ac823517bd122e34c880f2ccd0b7e17b812102a20b7c1ed838308021c64622440187861c4c3b985670ee21d6c69885d685bf05442b082f702420dfc2c383c32a02168c4b0888705921f84b28963708c20b7c055814d0cea1004278857f2756035426284c70e0e1c3ca9f840d190e122c34983d30652247c5e88c070e8222da1bfc3c306fd0b7e4b0823508c105460a887db05ee04841d8826f0ff630b416f8ac887630e0c1e1828903710b7e3b282f702420e0c1e683b102f61f7c41e96512c6e549c1fd823b029a5a2c16f8839072a23443f9877f0676437a0bdc105079a05ea3fdc3cd0b0e0ad4bd141518fb60bdc09083830b0e54042d188870fc25944b1b8ca1016a05340a8968b03720bb42c385a3110a43c413782f702421fec89180030b0e168c44387e1110a43c438982f702420e0c1e1846117a2100400e83d319f619a4afd8c070b9e15140b6855114ea150a3fdd201000625c23edc3ed05ee04842cd83830e2647dc34e8c330aca1e3494c87630ab21f4e60891e28f9b06fc518469f9f4a2caa2fcc585079e5e8a173c5870b462214afd953f1062) (q (ReplayFast.packedGroup 6 0xcd40f08b9b173e056417342b7942a168c17c88872b3a284a148c63b18e909be26a925e847f1d944b041d383a6301a11dc69d056e1a7416c80fb19ca3a4a0f6c70d148502de18f87ec800f08ec00380bf216e08fc05b80d501ae151c23087df21e250dc0f68c0307ae21245b7423b817e02dc11d91bb01ee035c0b491fd000e08d44ae8b29015e551a11dc23b000e02fc85b823f016e035406b8459099609bc0f6817b0fd909be1ed83d716e908fe00380bf216e0aec0038c01047e08ec00380d704de20545d2952d0fc21a742ac888718ae131a137c007017e42dc13785a4847f08ec00380b701aa035c5d28b29180650dc0ad87a28477001c2a3421383aa06fe0a08168827f1a746864007816e035406b83b3000e122c2c383cd020a07b43f690f10fc220f4870961f23620fec0df8ca12daa429c11d813f128e24e44b7884905f658844b841bf891604140038908827f122c05f80070b0e02dc06a83cd03da43c441e91b10fda1f84870961f07660fecaf480d72d9e08ec11f80ab099a03dc83382fb0f4e0e541098cc4800f02dc06a848b0b0e0f34af481ed0fda43c43f0883d21c246c40a683650522001c2fc81bf099a1ddc09f8b38837f161c1e681ed0fda43c441e85f9110a06fc5a240078b0e03541e681ed21e222143f680d7098a06fc5a28b111092001c54e44c58fc2035c650952d17650a462c380d5079a07b43f687e121e220f414884c50bf31f84853952d0f050a462c380d5079a07b43f682910fc2131606b952d16210a461e6858701aa07b4878883d0fda1f843f9845905210e562628c8119e10a46b0f83cd07660fec11d96d5236243842fc82fb072a1d9434e8c2c84fb295452b96fb0f05089626b827c816f02fc11280b70ce20a4405b80bf044a035c34f810512d625243e2870f109224ea387c5871862356a34fc0cf12060c847144291816e02fc11282910ce3227c85b85a50bf7221c18fc7e10bf502de18f84cb016d0c7e05b80bf044a0a4485b8a6912ba2ca460194fd29ea133470d87df21da530c342863b0cea1bb2148c0bf044a0a44518810512550a4611280d7063e04144bc8949020a0a444aa837d020a0f341d9952d02b61f7c4d88c412f210c7e05f831f0ce22a1218fc0bf044a240a05bc225016e2ca405f90b70e8102de34f82250e1e02fc51880b71206438ca7e8a430b060c7a34fc0bf044a1a7c85b8b290e8330040e1895c8d3f089405f869f0e1f04144bb810501ae24ac08283cd2cd633f441f469f81ae02dc528921b1ab51a66af48f3b04f258aa349c4cf175d04fe2678b32816b28a46508a4e8007161c2d18f75110a43c4a2d88870fc258dcb2880b5027e43c4001468d96fe18946104225844a2b422a3c0bf14310aee06b84610fc2221c15d44c78b0e2e94a9687df21e243b45fe8b6f07ae5bec0f584c718050aee1fe85a482f71f8467740078356040435583b3079a161ca96815b0fbe1f844d8979121e205ec44390df03da315c15d804f000e206a148c291116a05ec41e431386ce0c4a112c2250a8e122a003c7c90faa001a2fcc0d7177d151e1d983cd0b0e40acafd85a306ca05b444387e125ea0782263c16d0e5e5cd4aa282a1252e0e5c40e448b817e287a18fd4e51501041e3fb8106844b02fc06b8225063e122c2c385a3110e1f84230448b949a54b43f088870aa2315c535446188c254b45854461994258dc0ad8ba2863f0c7c24585cd0b0e0f3406b84c72f462c4415287bb08c21e0a263c547098d122e05f868d0cf51186b47839b09150c7e112831f0b0e0f342d188870fc254b42d18891108a221c3f080d708c22a3a18fc225017e0c7c69b85a30b4e21a4632431f81ae29545148e4f149d089611280bf14d2161c18f45cd8b0e1732112c2250bf202fc346cd370b4615442ed45f98d1a0f342c384912f4653e42d195fb110e013c3f090e12c3e04fc011809d1006161c3dd85f88d1b02fc33d45f98d3a1e0a112c0bf044a423418fc5a304df221c3f0952d046b035c5d24225846a09bc26685f90d1a02fc112952d0fc220fc22c831e8bf302fc33d8587079a1a4cbd1423584de02fc11a85f9211a17322fcc4cd0bf21a362c383cd2f46168c15288870fc21a322fcc0bf0d320f3ca4385f90d7e288a34cca8b09b6156453b423581ae09bc2668ba5017e0ecc11a8587241e1a4e2d182a5110e1f84b6b961e846b035c52a8a29046a295a346d6d723dd09be56e826e8cf7035c50a426f84de169c44387e12a5a035c5a687828c8b05a40ed92c484df09bc05f8a1f098e2b4230cd647179117ee8458bf484fb09f42d245d7a38e25c225fc4e10766231223cca3f1291055eb88815688c359ac6508bb682af0df40ab421796ea31f45c740ef8b062f945e9970517c502fe05f96af01dd02fe07783ef0b3202fc10b8aeb0b06315c442888710e21f84a96847908c1085e10b80ef15d6160c62b88870fc254b41d9950101f2035c6a98c5516122c541e49354842f03bc1f78599017e035c4b98c57110a221c43887e1042e32dc23cc1f502da12fa10bc0bf12e6315c44387e1042e54b407c4217817e25cc62b8891108a221c3f080ef01ae54b449082171aa6250a10bc3c92cd631544a540ef817e085c077858508f21736a7f952c88f303bc06b89490b0a035c5a8446181ae2514a808b0a81df03bc63e8c0281df) (ReplayFast.packedGroup 6 0x39c16083db18863fcca2d91390e3244fc0b68bcb25ca0f0a08ac00704ea039e187808700e6039c6018587000e1a9c3a083fd0b4a03f60bd888681cf039c0438073000e1de407e84f7023d03f61ed87a681cf021c0398587000e42f42d28885110e43c44358bf517de103cb608ba5078203342838cfb0652145c29c8bca810f01cc00380e71102001c0438d49031a001c0438d4907da08b416085870b3657a42d280d5110a221c44894a121e21f8442290df2c3e43848d8816d015605341b2811509f604d4041877d24ad021e00386a7010e03f4152818d2d8503f62ac808f079a161c263836502ae212c2d28aef09aa0abc55340e7800e039c160822d2606001c07380fd011e01cc16083cd098e0d942c381570b4a09d40c6caef09aa2b8a0abc885110e43c43f090df21c205b40a6811481fb039c0398007045a0b042c3859b078a09d427d8c112bd2169406a8887043a1f84b0f90e1015605344898263026a020c04493f32f3e51fa073c073061e001c07e84cd023e0ecc07e80e715dd047e1e282cf0cc219dc111969d197a1bdc922951d0c6237b208ac08f22a503f62c385a5110e1f84b0f80ab21c25b0c15295e901aa0ecc07e815b0f061a641458c2c81fb001c3308677197a1dda077c22d05824c0a073c4d50d1901fe3498bb280e70c3c0398a6900fe01cc0738559011e001c16082cf078a051c35280ef2a0a541c7b1818f15120e7c1d0811f085e398c28581990cfa222c23a40ef80e6001c0a38c03000e01fc167807301ce15640ab814705822dbc94d83fd2be2093a075cfd11805039e00382cf07fa0b0415283c5028e4a6c073855108325414a83850d07420f1c08f812308ea063c01e826b0c9e30045b78c031fa21b5a073c007028e0b3c073929b07fa0dfa073c007078a166c16784fb07fa0b041be90ff07ce54240c684710cae159408f80e70246073421a83a505de130400b9177007a09ac3358cf506be49f46098bee80e7001c03f82c1059e03bc00382c1060a03f40478559022a3c0c929968d0526039c07580730dc2542cb1693e3007e59f43a99210822b055c003830505820a94b298d4c81fb001c16780878b361f4a03fc07f000e0d1c50f407f80fe021c3b48a69000e2204077c0ef0b0603345218a8314a20f2c1578d4c81df0ecc5218a831056131205ec5590e6245b490b86352e89021e0438a69010e593c03f83b314862a143128a82810f001c04380c500fe0c1417b8115017a26b40778b6f18062fbcb828c0081df26b400383050d4a0cfcb2980fd1fa65c6c0778367205503f6b2989ad076e2e1c07e8b6906ce51a207ec0fd16c5021e03f8007010e0bdc1828a6907660822043c07f000e021c0f883b714d20826b278a430e1a2a14312962b10d229f20f8c5050f05021e352800703e2023c2ac80872a0a541c544839f072e03ac1a6842f1cc6142c0cc8208810f021c94d83fd0ab2055c2cf84b71109021e2ac8157011e001c18283b72ca6021c2d18585135a2e2c616818f055e2232043c88711221f8442290e107f205341b2808683e3001c05e8c1103e112de8768b6f049e300a0f8c007096e0c1205ec5510832541c05e850d03e112de4d696c0867f543c4d6856a85230a449c6407f800e1a9c03f4291811e0a4433f854080ff01fc330800680ff001c2c6807e845f2cd45ba83d117a102f62a884192a0a541c2cb818f0ace15cc2868397074203ac32280bd067d01fe003807f060a294203fc0070cee3ff42ef946f0aca06ac08085a700fe022423383a1045e12da2d3d64f05f6356a03fcfcf1f32365469b807f0b4d15ae1be9509031a168c44387e121c205340e680890ad62bd217dca79099e29ca139c2fb04e5085e10b8a488f4f0ff467487819fa22dba282c30514aa29342828a56831f063c0e74073a20601ca3bfc4d518851dde098826701120842139c3d90eca09ca346c5870d191da60a380068e830e0c3b4428986ea0a220d2c10103491ca63c88f7486170edc185470fa7d621d234fc3e529b9051e35381468ce312448f5460bac663ef203fc49900fd17e60d58c7e8ae3146c2b8449d835612722a6c1db0ff100ae0ec802a8a171ca428545478356274213bc2f704ed048617b8120819b0bdc06641df85ee077a074c1ab01d10dc60d583708147124405140818356020226ec1011c250a6e1f2829a84e30f4413844c787663c82262c7970c15119e1e2957288b7119c22d448b88ce108a03fc02100fd0e563cb9354861f22040034305868e03e20e1c38503a90566493892909ba2cc2022c1c311f1001e022848b060a056400385cd0915001e0039669077e035c4908b0f0f520c3a182c15927aa001a0acc0450916173406b8b15000e0efc1c280d7196a518c64a83df16122c5c3c1915f1c4e5be45898b0f09b60cd45864045860a05641ca80072cd2033c022439582b2245a19ac3bf003e55148be86690c6a153218fd669220a1072187ccc70f050c1600383bf070a0564a6742e78fce075a15dc58710510ade2ae97a484430e1449b415982b215447e04141870a021c2ac808f2b6607540a081a882b3001c1df80bf0356035c1c28cb528c652f464a83c72b4a590c7e08f8919c23d542ac82b702b20c0c1828ec31fae56cc9dd92a30ea208847cc8d951f920c3c7b241598f0608ac1dc95fb0b46221444388310fc2))) (q (ReplayFast.packedGroup 6 0xb3458a420f877e083c3c889dd173e295c04083d102aa097e2bf95cf2e9d083e4ed8bc714aa2e741ec8a44828f02ac1df820f020e05044ce80ab077e051c107c0810afe573cbbf414780fe041c5034141828250c40554141820e09dc0a08b99028203e40838277028e02044408b1107722944a0896b10fd9051e13b89d4828302ac083827702ca0efc0a08c95028e2664040818f82a615fc9b18eb8828f041c12f95d912f9050605581070a36128a083c0ab2996041c0a387910156146c0c780f9196a19e41e38141173e295c5d8818109b64aca0c7c0ab020e051c03f851b05ee24640a087910b064a0caec8bd709b65b020a3c0ab2996041c055807f028e03e465a8679078e2f1c52a8c4b1739051e48c824f1445041eb4080ab820e1e5c3c88c030156041c3cb8277028e2dbc4f78ba52d4e29a20a3c0ab020e01fc61d872d01a61e5c13b898d24d215fc0b2842f0ede1d1c3a28ef90d823bda083c0ab04ee01fc0a38795020e083c5c9904f118e22041e5860524f1041e13b818f19d62efc1a18107139259b45234107852e220408396a7140d041e1a1898f020e0d020c7c37f031e220419f8346831f02040c7826a86ff03e461d80d30e5a5dfc38392690ede15fc14bc0811341051e055827700fe160c4f98ba916e6020465896a9076e5a9c44087df0fca1f8c3f4825f099a29b4596881310da2f3c1158ceb18161d941ec88310afe0edc0a98507260a145c2b1870705fe1034243876f17d2130a055c14700fe498405541bf976e2e744fc8b14828f02ac3cb807f028e45ac1be93b90e620a5c2b281bf0e0e5dfc5df414781561e5c03f8583028e0d1c19f874111020dfc1c5ca7d14aa21a4b604347948e2d9caec8782867f0cfc900834706ff2f8caec8bbe868f0ecc1a18a63020e287452a433f8b0606141278bbf168a307c3158c32849f57645f1418594fa21a4b3a91e4828f03e461d92530e3205b412740ab81561e44601814722d60df49dc8731052e159420c81be828f01fc0a3815194d205449008bcb2bb22e920a8c3fd02a1051e28d81e724a6051c275818511d20cfa138c3992c99093e28c952c837f2d643b741158de606fa055cc0100ff01fc9ea899300fe52c403f82d127aa5b7c90f863f2cd20204055878301ce27344ee83d1189502ae4be95d9133101fe055812100fe02ac08a87950cc21c4c8f38383271a0d1a08ac6610e26479c0908383271a306c2c18c2112ca2d1a055c1150f2a01fc2c180ab049e133427880812151093e138846102ca160c0408a0113ba26e4a25850702b61f843f48291110e16842498c990ac502ae1bf84f109ee133403f81150f2a160c12785a1059e32f41e2969d0cee177c44387070e161f841c5961f0156099c13482310b9e18c4377861704220224654437f80fe04543ca837f08c315fc33a876f0e0e5dfc5e0438baefe2ec21bfc07f04e204543ca837f0c76023ca19840d15d22a741c58abc86ff09c42c1824f1836133c610424f8b42221c3f090e1194e5b045dc8965162d04561bf807f049e13dc13881150afe469c33a83ad0ede1c1c21781e10fc621b4bbf9305139d10be0aa86a8822b160c04089ed13ea273c35481150eca141c1e1c7df0fc61f8441a886d110e0f0a127c37f049e01fc138842f06fe160c04089ed13d625944d7424f89e2093a1bfc37f085f15fc33a876f08331c1c283948517490f0ea7385a086ff01fc1bf84f70c76023c1389433081a11843f1886d0a0e1194559438b8a0e0a421bfc58306fe5a7438390bd0b42221c3f0886b19b6141ca968515081e2e8a1bfc58308c21f8444390bd0b410a460ad917b289509c613a811e80ff01fc14881e70242146c42486a7099616ec040824f034627144f1818119f632bc3f687e104e2274c65089aa84e333ec0c083af013e0d9c1708270852301fc148856110921a9c26585bb0102039c1bf898523f625fc4c4898107923c7a1bfc5bb18761c64929816d13c60bee43d9561104d0a4603f84cb049d097e0bc825e816b0e6c691407f8ac2212435384cb0b7602d456883cd05f60dfc3c18bb3162201fc15384e505210dfeaec8bd9163a2d8ca2580790a0e056c3f1849922010bee2c185a12566221c0c087e12a5a2e6205ac4cb0b761a9c42485610b060dfc1c580b50b420bec1488a3114f2290c6cb83651e3d02d644387e121c2056c05a438b8b7621242c187f5187603e4929866f0c6e1c640b6838b110a168426686f7054a2104562437f89961a9c28d8347011e1d7c50c85bd18750d1e2c190bd06090cfe5fa8a6916522e9461d925328961c640b6851882a3160c0a885a08653221444390f10fc233ec30c43058bf61682033c06702610bbe07491f504d50a4e4e08aae84d7263c0518a7c849f19744f74223810e082407c89d5031a1e2406b42099a6e315a0f8c4cb0319074e04389ee831f04845af95d913cd0636043812106e227540bdc087024205940ad8ec282af0ebc3124135810e262a08ad44b135d039e13b80f91305021e00385d300e7001c073822d05824c0c09a80730b0e021c08a83fd0b4a221c3f0800701ce0b0434d815719ba3b641c18bcb03a62bfc9214157826a15640398587010e04541fe85a5110a43b400380e7058244e45e58643078504d600380e70d36021c60180730b0e021c08a83fd0b4a221487690f1000e) (q (ReplayFast.packedGroup 6 0xffc8f7424180fe5aec04f82410d3a30c41278aea84bf01740d042539862093e2c196c0848301fc04f81c9877e0b5c94f414189c2135c53e409f813e175404f807f077e59a42dd96bb10921a9c2ed929f054a07240a088f48393176c48b81c90f0a19b437f87f12d960f4c5b241c98482093ca7a87df21e20722127d5d915f50906b498f0682830c848f787e1110e226c2d0409f813e05020fdc51b03f5050603f81410d4e132c0fdc89f08de0c1204fc1fb18aa027c03f893b00fe07ec35384cb18aa16ec04f8df112aa24ac290896a84431c1cbbf41fb813e01fc0a088490d4e16ec575893b12aa240c454892a813f050457584cb0b761a9c424809f1876034c38c8685022e365c5b18b0116fe0d9c8d541178b06045c58e8bd909ae24ca08bc2ad06ce083c420883f02da1f8425d80d50d46469459c409f82822bac2dd86a71092027c5218b6308e62c0204fc14115d6132c2dd86a7055a027c52f8b1d022e2f6204fc58306ce027c1078a791086135c0fd4215a2d61a44bd0837d0e620fa4a55916d23be18dc7d8420f875e504a0e4ccfb16c5053e7ff8ff5089e366205bc55909f902ae2bf810280ff02ac10a809b0156053c0e480b700fe083a10ac0ab029e072405b838115ad083e16280cd15ad0836ad18694829f02ac1df814f041e040c2bf8773039202dca29820d080e026c1e383e10eaa0d3414992832c9e08840ad80d51f0d08360559453077e053c10781030afe1dcc17b88812a8a08340b2801f039202dc14983b7042a10141e383e12c9e09043a8815b2cc23ac47558c991d761f7c3f082f9110e20c42d0822b0d9a2a6a120cf49095a3ae210ac7530eaa0d34110812702460852110c6a5193d08560b2941d1f6e3ae47d48d8908a206f20ccc1d927ea066412995b0841f02ac0e4814f016e0e1465a89190aa20f1c107801f0e661d8430892e502da0aec941420f8156053ca398551070a32d41e38919039202dc941964f041e04bc11081d702da05347c081ea841f02dc0e480ab029e0e142a89453077e0de491189192c9e4a0c65a83c71efe056cb3087df21e207ac0b681d11ebe0cdc564854f158645dcb4a8ac0839302ac0a793d51541053e03f80b7029e216a0dfca0d0f22282a0a7c0b7015601fcb3480e927aa280a05bc0ab00fe5aec0a780b70946480410d85811776064ea1889a314425aac563414f81565aec03f8373016f5a04055c14f015649840a78797016e02ac03f94e5019a2efc05b82a1072e1cfc0a787970156064c2bf87730e0e5dc45f14193816e053c3cb80ab29ca5abc1a181030aa2064c0b682bb1505053e0558e3b029e02dc03f94e5019a2e920a7c0ab1c760bdc05b873f2d5e0a841cb81bf020615fc3b98707085e59843f18823029e261c6518a58837f02dc2a8819302da0a841e396af057629a20c9c2a1073e142c1cb872f2e6a207461f87110ee502de03f80ab0ffe02da055c1930f2a02ac5784193832602ac03f81c908b206fc13a8459042a15dc2a88bab17462c2c107858512ca2e8210ad50d174e1c545fb41c9832601fc22c81bf0326116405580b70aa20724107c2c909ee18ec15941c9a53642f4b6041bf820606fa0c9c0ab041e1e5455780ab00fe033410787951782083c1e5879500fe03340e4819302061634055821504630d044d3422f96ae20fa10ac2a71539083e551807f019a2e940c981c9020601fc066858d165201fc06681930392040c2c6820f1fe24fec21796610fbe205c0b28eab0cea3af439b80010d560ccc117877b07b208ac118821504820a02118c1930392083c08191a71fe201fc06683970732059439b835b0eaa47c44cd422f8e461e6c46b88b8841f07240c98103041e1e0c5ae89bf1fe20b841b495a8841f01fc06681c90326040c2c68231041e273c5268b951616504421787a2841f064c055822f00fe03340e481030b1a083a118c0ab045e01fc06681c90326040c2c680f9041f469c7f883ad0e0e083c3b28abf05c210bcb3087df0fc620c4411822b194626ba107cbd113ea0da4ad1419380fe03340e4820f059e15440c9420f95a21e54055807f019a2f040558ad10f2a2abc0558ad10f2a2a740558ad10f2a0724a9788791595064eb4e867728de32f47fe870b0ace159423382310b9e151431881930ddd072603f80ab109e02da055c849015506fe4f880a317ed053e44489ee815701fc06680ab02822eea055c07f01561a9c26585bb02822ff43848b87183a2d0c2908be082831214150839f072e142c61794911c8902de03f8bfc815701fcb578ceb1876494c38c816d17fa0bec563407f8156514c05b807f0f2e38ca03fc07f016e229c60040b7816e514c05540b7816e02ac0a080b70f2e02ac03f85832d8e1a7434d8a6507fa29a40a3c3290b4102de05b80ab00fe051c090869d16bd051e05b80ab07da01fc2c181010b365b1c34e869b14ca06140df91f718661c4c69683830aca53643c592991a061d8c2f8855924320cb460884fb0392584a083c56d029d02de0559453016e02ac08381418d3a2632083c0b7015601fc34e8081140d02de05585bf01565b1c08387970d3a299434d8a69179602dc67d410781565b1c17b807f0b061a74532824f071502ae0a0810704ee02ac03f83bf028e1e0c07c820f2aee09ac3c889dd14ae02040aa83d704bd09ae4ed8bc714aa) (ReplayFast.packedGroup 6 0x1f603e87910f2e02ac04f8c0280fb06743ca807d013e02ac71d419d80fa027c616418f8c260d7a055c07d013e02ac0c780e9110249ba055c3bf013e063c074857f0ee61c1c8be864f0156083c03e928329ea4ea4bbf87e30fc20a4c42d94851046221c0ce855d194616842708ac8831f085c03e809f1d8902ae11c82f7042e05941df807d013e01fca6783650156063c07440ab842e50c41df807d013e1a5410695d90e0e06fc0558772842f527410783f300fa027c03f89190456085c0ad952d0fbe1f8c3f0886d110e08f43b285850f2208c451a8a7d05f2439a118d52d0fbe43c4bc3855f04622c1211ed52d0fc2221c11e8141146e0194b2185a0847b54b43ef90f12f0e157c5838231849e439a10bc07d013e08c40a089b724ba085c8578a7e846353d43ef90f100fa01fcbc382310f220e24a1b423180fe01f42af809f17263e5c627422b92320e141df807d013e01fc440801f22fa55142bf86690ee61c1c115977f10ae15442a2876105ae18442018543078e05b415d8a230f2228da115c3bf0afe1dcc383917d0c9e0e1410793a929ea1f8c3f0886d110e5dfc11582b70bed08ae03e809f04561e445bd8335171908ae5be8335171d083e03f809f00fa25e43c88976823709d408d41fd80fe24940f2879505bd07960588b2680fb07943ca807d15a1079604f8af0836f0df467b41598b061614506407da96201fc11f807c81b30884b4e407d813e05640f287952c6606dc03e823d29ea1f8c3f08823107e03644e580e906da16740a98ff1071a0c3206cc07d03ca1e5404f81592c6606dc11e94f50fc220fc0fe8b6901b254bc5c289ff15d507f61b3820e81b307943ca809f00fa3fc438397712efe03645b441e5836e01f45b7411b935e1e544dc40db913e168203ec1b702b2027c17b807d0f2a161406d811b135e03a46588ff10fc61f84383816510da221c98291f10bee40bc575411b8456056415483b500fe06dc06d807d07b21d9417b94f5015e491c3f2881304920bf40b282d31d5d036e03e8795036e2ca4115815905520ed403e83d90f2a1d94a7a80af248e1f94170881304920bfc0db82b3179501f603e8159013e06dc3058c031a0208c203ec09f00fa2d1a06cd52f15d501f603f82cd019e08ac0d58159013e06dc30586ab29ea02bc3f0883f00fa0f2c2928c5d03c901f6057822b076a53d43f28813049207f43e8809f17f61e6c26b88d511b209ac08d87c101b2036c03e87a1081e142414842cd9fe21c1c0db809f18063924159d52f2efe2baa0dbcaa900fe06dc11fd69d0442439a0dbc09f2cd205640db810301d254b43ef87e30fc221b4443899f047e26e44da87650b0a056c17c423f89ae269c2c28932836f59a40ac809f123250c40db832123de1f7c50883b70456289450b8765289906de0ac96932f0d0326064929c82b3027c11f80e902b20acc17182cd00fe0edca96815b0fbe1f8c3f0886d110e06dc3b287950b0a256c17c8aeb21ce54bc49281170456513217cc5072dc216820dbc09f02b208fc15980e905c60b3403f897112c206dc17c8aeb21ce54bc49296192f2a045a17cc07f013e25c4a9687e1110e1f8c436815b0b06141cbbf85a10a2e1c1c24c969d124a25c403c89608567027c074807f1232040c47588f312e61d942c2850705ee18bc1e19660847f056404f807f2cd2469c7f88881059a0eb438389252efe08ac575823f2a1e045a11fd52d0fbe5dc411f944c85030df467a876084832d244b84159813e0904074815905c60b3403f928b2c820a0457590e72a5e249408b952d05661f7a171c07f11ce1e5447942cd80fe2be2159c0cf076e08ac159944d0bae3172140c09f00fe54b40ad85072efe093caec87e30fd21c1c08b886d06fa4e3472387650f2a158ca73895a82b301fc481809f048203a403f815911c2040c1eb943111de0aea0acc07f127601fc12083f3013e59041eb815912e6439ca97828105671d941db952d0fbe2554a26822b12550a0603f80cf0d56027c4b8879b125e175c4ac923911ae08ac4b4889d1fb618ec3168c7082b3090403f809f2c82056414092392bb20b344a84281abb2254a0acc07f013e590412082810566178c1ee838505c6093c0ac82cd844259ba159c07f12290a064b892392efe1e7c4b4424180fe027cb348ade822f01fc4ac8795129d027e120809f00fe166c08b869b0d3a033c618850103f60a043cb8e1d054302c40578b3e8503027c12081170d3601fc34e81fb0b36140461880cf054230ec06987271a06038c14082b322563daa159c6cf1f8e02c472f428185023872150c09f0482045c34d807f0d3a539457581fb0b36140461880cf1c3a0a044c68a65064257640d2428181622fe20fdc07f1c85045e03f82cd2d5e2bac069868518761c6467583ef0b32076414081fb0f2e027c17b8d0705421924159811717110b3614081fb0482027c14ac79700fe166c07d8295059a22046189588859b1e5c14a807f01f60b6465c8e7a850301fc04f8e3103f7090404f82f7050201fc14b96af15d633ac1f780d3187616640ec8d070c920a840fd82b3878a56541a995d08543034c683864718761cb493496af0b3207642bf88e90ede4b1c18b429780fe166c60084e101f6339426e850111020b643008e7a85030904129c07f12b9090604f807f0482439c440825284d7))))) (q (q (q (ReplayFast.packedGroup 6 0x206015808103e2039a040c0e7017a046c04088931a9252ac5758103013d046e01586a7000d039e015817b01cd045e01585cc8207160c1d7802b0626041447240e780fa00ac07988810d3a0c4205ec07d0056074c03e80bd0056039c6a4800713dd02f605e807d0056074c03e802b15d6439c05980070476239a05ec07d0056074c05e807d0056166c34e83fd027d02f603e802b0622140c04080bd02a103ce2cd80f281eb01f407a40e781f6039a07ac0fb0056039e715895c816700ac0818065000d01f603e80b3058a18fa03ec07d0056166c457869d016700ac07380f90f0602cc043818d04ee086c2ca89d5177629440159072816701f401580b3093a22040e440b380fa166c07380f9016603ce01588ae81cf0bdc1df807d2d76039c48c84a30a1e067a073c02b01ce1274658821b0fc2160493140e7ad7600ac0738087031a086c2bf858118c61c1cbbf819281cf5a0404040b38056220400380808147166433340818056020204fc02b000e262a040c3e30bfd01f6015807d2cd20dc44d0407f81ba252203ec02b2612001a015c02b00fa498404f802b1c7601f603e807f240230cc8fb8713024215943a0838303721c9c04080f901a63c0c94c8d0301e603c43b185f102ba3cfa040c07f0e2602043cb802b02420e0c23e8aeb0b061d0490080a3030901fe04087970056028c03e807f0b36045c52a80f90d3a1a6c51f81e48103027c04080b30d362ca2059c0e70056027c03e80f9052d0206040807f04724804067802b01ce051c2cd80af2a950206073802b0146027c03e8ba916a62932015c09f00fe02cc07a91e7033a07ec015811b0f2a092c3898c33070615dc327938d15d6160c04081fd16821c0459b408180fe02cc08d879501ea479c040824b0e260e0c9c68e470aee06fa08dc0f5033a07ec01580b323ce03a404f87131866193c10681fd164e046c59783830b0a4e343808b24841b03d438991e7010202cc04f807f04960e0c2bb938d2a1a230c499402bad3a19dc01582c3261907ee05980f523ce03a404080a3013e19040fd879514fe19842bb84d7037e28da0fdc0a3013e02cc07a91e701d219040408a670cc215dc26b81bf1459067607a91e7010202cc051807d01f203342c1819d0f2a29fc33084d7126628da0cec0f5019a160c03e80f923ce0204051809f14ce198426b8933145903d6059820c810302cc04f807f01ea19848f387131866020432782e3070615dc9c68aeb0b06039c3ca85d70481039e04f82528167158403e80a3033a2942051c0a30166498405180b3013e38ea059c0a300fe02cc073869d1861039e05180b301ce051c0f3809f0529051e270809f00fa31849008ba881cf02cc051807f022e480461840b3814601fc2cd814703f602cc12580e70f2e1d040f2c0cf0542552a073c0b300fe07ec12581470146027c2cd8741019e140470e80af03c902ce03e80a301661e5c5df40b38146027c03e81fb028e079c14b8ba30d362c2c05980e683f7028c04f81fa828f48040a341bf936e2baa0a3c0a303ce027c34e8117052a0a5a08bc09f00fa01fc4a587971289039e03f859b014608e493d40a3813e01fc073814701460834125838323ce1c4c9c688c30f2a27da051c0e7013e01fc07a88070496045c2bb838315d6100438c80a2828f039c2c3809f00fe06fc10791e7049619844038c330aee0e0c0678aeb042a07f470b8e1d0dd238541fa8146842b161c499420f81ce083604f807d17821e545d241bf81ce027c03f80f50cc2479c403892501d2045c17183d30aee083c57540f5813e01f403f89450f2a2532073c56101ce01f442484cb0f06098472e40e78ac206fa051c3d30429027e04f80a301ce03d4900820d296e0bba106c0a311321c0c05140f58146027c03f92011862027c0518c33240201fc106824b042e1e9438980e7076203d42a8864f04561e44578422b8b0e168444387e110be033c7f492ed016239ac25240f581ea0bb46199201218e1c4c1c083010e86156415e875a842f01fc051820d0496039c04f807d0f06226490089a914710836051820d00fe5084125420d80fe028c04f80e704964804579858700fa15c43c1889904960e041808b030ab224b44b2896681cf5804051c09f00fa039c0518881042e083407489191455085e03e809f014601fc073850f14a1083603e8a550f22295a073c09f00fa06fc0518881116601f472e94510f05028e04f80a300fa2b5a051c1bf013e01f4b5d8a3f162226dc5dd409f8cbe083404f966901d201f405182170206274c073815909ae09d449989aa842f083403e891914a1028e106966900fa01fc051891911f5083632f820c842b0604629420f8b0e1684959888703020c8a106c09f2cd203a403e820d0146040c4ee89d313ae0f6c26b8e5d25661e0c0c082c728722732106cfb3037e01f41df87a90f062c4412b9786814701f403f88e30146251a0dfc07d00fe252204fc561013e1a9c54b409facd2027c03e8261033a21243c18a51055203743e7409f80fa01fcb348081013e092c471409f80fe06740df809f12e506fe03e807f0e7225220cec07d0157315407c409f80fe02ac0ce8903013e1fbc3d7807d00fe2524147871912aa060465d419d80fa01fc10a94ab0ab2207c43140ab80fe240c2c187eb013f01fc67d895500fa01fca55881f1291) (q (ReplayFast.packedGroup 6 0x14602880450b0a008c06680f880a3011401180f9005601fc04280b3050601444fd9669140d021601180f9008a01fc05980852dbe01fc01180f9008a02cc042802b00e608240c683e105ee1a941df801f226a50c42bf917d0ee610147e985cb017b1d249b181992e3502ce011891900fd02161db82f70c5e078404087df12e643b405996fb2cd223c203fc04507b2008c07c802b00fe02144f782ad1a99021601180f9020200ac042407f804603e402280d901be02f403f83d90056056c4b1979080ff00ac0228585004603e405f85a5099a01fc039811f110502f601180f9010202f206fc02301f2036e0158087010903664f7802b010e257205fc3af07b2221444388910fc22114b3083fb04e60fe205ed0e7005602fc47640ab805654ea022c02b004601140d580f905ee3bfa022c04501ce008c07c82f7014705940ad802b1d85011601180f9005606340228085800e439c040c02b041101160158073031a02cc50088f302b20892011c0730056008c043804501021e0c52489810b0a02f2040c0ab01021614022802b0046021c13b818d01b2168c3948a552cd2021405140d98b0a033601580bda9fe32c2055c023008a00ac09a4081817a01160408023008a02ac015808704ee03342fc802b15ce161c07e85a2819b00ac0c6808713aa59a4a9683b7136227ba055c02b010e09dc08b8729177d01fe3d9952c808b008c015808704ee01cc01585cd1781008e0228a43015609dc022802300fe0f6406680db2cd2036206dc07f00460114055827707b2033406d802b14d2451451840db87b2033444080d980560dc44c482831305033601588db11f617e4aab88fe815700ac003888100460114015800721ce02ac06686610056001c7d98d37149e0c1c52640cd8056315a055d0e70cc2036447d40a39122211401581e314d101fe02280bc80fb161c0159262808b008c01580452cd201f444080d7000e05948d38ec3075a01fc0ad878280ff00ac06b800702ca3b0c2c38d4b085d01f6022802b1102035c0038cd0808b00ac1b8807d04ee011405180ab198e01fc31940ab80560dc43c182831385028e08b88e280fb008c015800721ce0f1433b807d01461e0c1108770814700ac00385872f0e43c444281050cc23ecc06d407d804601f4040c1170f0501f6015800721ce02cc03e83d7005654fcafd8c45290e3f0428f827f0ab23e9c45f8f6480fb00ac0038073022e19844a6404580560dc40398a011396331c479402380462a0c03e80230056020487380a30b0a01440228a26814700ac04090e700fa1384011807308da28da040c08100fa008c01580a301ae02ac05ec0731509028e011807d0102028c270802b0156001c02887831302289c4658227147650c451e40aba22e1c1c028977f0f05028e2c184e100e65b0452b408180e602ccb21802b00fa008c4128885110e43b43f0808103be0144542408180e609f40158081197e0a0c520408180e65e3453f407d80e65904011890511f200ac4838cbf119e20ec2d140238046077c066807d00ff00acbc390f1110a315a03ec07d004601fc01580cd00e625ec8af895702420dd40ef83d712de315c28388872b5e580ca9f95fb10d61c6c38e868b01c2037c0be84110a2a145c383814d050d01f601181df00561ed401580cd03be161c055807d00ff00ac87a80d680fb01cc6a380cd03be0f5c01595fb030225640b680d7051601f41ac96ed0c3a1cac6db402381462e24011807f017a028c01584e107b61e0c2c38c9d010200ac87380070f06161c67283e32d5650c45b14023817a01fc051802301ce146c27083db0f06161c0158c43231202044de89bf2872220416b40e780560c3a05ec0a300e62e2a051c07f00565e1c87888850b0e168a03fc93b00fe02f44bb90e700e61a24352892b0556028a05ec07f12ee00ac2c380ab997e2d3c46740a385ae3dca03fc07312f1008e011807f0abe1e0c2c396c081030ebc1ca407f81665e1c87888850056331c03f90ef18ae308a03fc02b198e01cc3da8c26804702cc4b9802b0b0e01cc03f8941127e24e42af876507b631dc64e8c4319d22214443871b0e3a1a1c878886b28b605fc0be851d265a122407287cb0f422254329841504de008c28b407f816625cc1eb807f00fa0204394802b0b9a252a040c073005657ec0c0943112b101fe2c3807300fe25c44a3815712dd01fe2c3807f1c4e246a03fc073129a351c4bd83af098901f6039896112be256c713893480e700ac040807300fe02ac03e407f805601fc0f8807c80ff01fc424807c80ff01cc3c1802b014603ec744807f0cf5028e353807c813f0f041ba826d05120ba49958191040901f603e802b0103035c3a0812080fb0204015809f01021a740398bbf00fa0204039869b00560dc400389ab11c63a6c4e9407d80e601f45d2408180e600ac051808704ee03e45288081017a00ac57340bd8056028c043827700e62752051c07d00560c4444080f2810301cc03e802b0102021c13b8ba4810301cc07c80f480e700ac03983710d3a01cc01580812aae2b9c1e58d9719d6290a040c073005654ec040807d2d5e2ff2040c07319621f7c878802b2a7601cc03e8a6917fa504439f8bca80e70204015807301ce07c4347409f8d3a0632039c11b010201f417b802b000e01cc1f78ceb078a1a6c61d87270145) (ReplayFast.packedGroup 6 0x63e2db8ace831b1d74061876283173ae46c481ad1e2101f603e801e830b163c29e856728a906068a493b30026002c0ea81cf070605a20bfc5f3048505f6610868916fd01f60be83c50afa1dcca3b871300f905f61658ad08267155c00f40c589de0314bb08133026e05320bdcc1302f6113421f8dc682f736e4223906882b3436486b86c3217103ae3c080eb16e9055e2da801e803b526420f90fd003905462b48e8c829b15ecaff91270ade526a0a3c083011204ac0928a99105905061be97450982172439a818f050104fe2c7854b085502ae055813587c232242c99135024e0422055c0ab28f2511c5c340ab83ce04d4bb080aa826b04d432889a10a0e042ca2384f516f2103c18c4135a88e2dba090c5570ec5047e798801e823730ec39380d30c2a20dc3fa4117823a0b9a089cf3320ba06bc77841119e1235cc0d98e9c820b45041c9410382ea05e453140fd992e30f40d68cac81f317a42f786f681eb1b2c73386bf0da2434a079c4772b3103c63638fd28007000c4b640ef80061e62074c00313b1039e0018bc481c3000c59e40df8006281206dc003181103660018b9081af03c40cd40d59d6e3aec2228eb4819b3b84063cef108823baa05fc0af01622a5205ec57d2e8902ce1f6940e810b007c03ec557191e155ca6a80a30b6a133427784f500fa30b461086551782510c60d407d8aae021403e40ab96fe511c53c40a3815630aca6a80a3185102ae2ab807d01463f045a385570afa16d427a809f0ca232f41e294972e8a177c3ba80ab045a0b0404380b3150a4ad45d895d917ad02ce2e4837d05021cd410f860d0d3d02aea6a86a50e0e13d42ab8c1b256a04bc0928087121e0e941d087530e8a184c1ad8e7916d25dc45ad40a38aae021204fd42d086a4c5cadb4087825654ca042c7931f8101f6a6a8aee80e715ecb7240658cea3fc42f08453224d017e6cd900b022238f2028c003182d01160718f3880574e3427e402380062ef200fc00315d900260018974800f2ffc001c02b003e000c06b8121078208b4043800703b20fac68d80090ce60b0c0638d548013002401183cf00060484055802b076601140288c6d0e3e23244688c430fc22114b0f811307f501460048023008a12fc001802b01ae0484003855b17c501160118009079e000c0158121010e02ac022871f2372310a022c003024200ac06b8087000e156c4aa402380460024001802b01ae048400f80070ab602ac2c187a521ea318435085a480470024001802b01ae048400f8087000e156c05587a512be253c87a83d50e3e1dfc4ad40098012008c1e483b30006048405585830056021c06b807321ea01141ca8c270ce21252022c00300e600ac09080871239008e00480030056035c0908087000e156c055858300e625645f590f509c212545ef4009800600ac06b8121003e1e940398ad4800f00ac00180d70cc200ac00180d7001243d40018121000e008c0558583008a0f3c028873d02822f8c38f8aba80a300ac0018121010e001c0228023015623f44808931120901160118003024202ac015808701ae007c3d2804511fd0026015800301ae43d401580030242008c055915f000e2f8c0288003024202ac015915f010e151c17b84bf0012254a028c003024202ac011807d0fc20f6c015915f01ae007c3d28087000e01940668bc925da31841c1814d19d23274b45829f0d0a0354175820100be06a4015800301ae04843898e8b010e007cb45829f03a2080402f9328800f000c090802b01ae001c00f40238056000c06b90f50056000c06b86610006048405585830056021c06b801f0f4a01cc0118a7f120e2a2c53787ad1049008e0018121015600ac04380d7003e1e94039800700a2008c4b0405180060484055802b010e151c17b8073020a25ec0048970800f153404f4003800e000c00f802b08b20632001c0d90b0a000c0158007031a007c0778051077200ac32d405181462c42001c0030056001c04380a3003e088cb8189d68007028c52880a3177e0364028802b000e04040518003162101460158007031a03bc00f4007810a0144003408581b2028c04280b303160214051802b0469021604280068167028c4a44007803e01cc00380e9016602f401580d90b0a168c44387e101462d44b7789208167001c059802b21460362059c07301d2028c01588810469001e00380a313a9001e01580d90b0a168c059802b000e007c15f83bd110a43b40558c6d01464cc45cc40b381b200ac2c285a3110a43b40558c6d000e028c06d84790166037c1d980be816700ac2c285a3110a43b400f80df22520f3c801962b2f460d9405940df81462e9206dcb95128612fc5ce40d980e6028c5e040cd929e457c47f40a381b6028a059c7190d0a0a9405940bf803e08b41e785850056463c1529574817b08b415f957481671a7c10f83e50056001c45683c5045a18e48b3867d04d21be4132408584ea007a040c3eb0336087c89086fb06c501fe9b1835e80a352c400f404580e600ac533964b224a5632011c07300562fec5e884d717b9007e039804500a217e435280e90afe0efc01183e101f20bdc015801f29921dcc04085cb286244d420280bd1fa50116028802301f20114042822f186d0146028807f138a02ae0158007010e439a042c05116dd020601180ab01f101fe011808101f1))) (q (ReplayFast.packedGroup 6 0x647f893130ee626840b2866f0cc61b741d694b3260207940de81f1021e06d40b681a319ea07843ad87e306ca4f1a0f8c123019e02646ac8dfd1c0e37ec700971d1c0506d62ab89a10aa61aac080810f03c21f8c3ee8f511d4a3aa474f93dd036907962ab855300323fc4989960703f63cc40b289a103ca055406341e59f7e0332063c0c71dde10fc77240c7888a031a0ccc1991e663ca42208f2c818f112c76f401983f63cc40f485530aae1c440f88019041215f436e8775190a4c04a4782d3021e031c09485b302f6019420e40c785a6155c0b2855326021d543a381bf02f6072498f88651342079406342098afa1b7410490fd083a00ec74742098afa1b7492681bd02ca2684642948f05a6043c75e82051d6e1264759420597da2eb45388417181d006610281fb03d2154c385871126021d543a3855700321bdc8e986752c0e2b640bd8099021e07241af8f1d158908160fd81e90aa61c2c38893010eaa1d1c0f88557291e3cc434282a500321bdc2e791d30c9e19d43b596070c5201bc4d0820502f6026408781c906be082404b8011002608dc9f883ab01360fc2104c00d026e21820e4d059039108161528adb154a2b845498589054e2f4ca1c8acc83f71b7c0fd8711003e13b427c948f09e608a420e8123040a15242ab9301013232a2102c6db003e13b427c948f09e608a4091857d03f61c4420e8c8503e21b7c371820501bf577c06f4205a8aa4c02091c1232abd07f604c804e83f71b6c0f341f18e22115a0f3d313003d03d631887350d2e087c31040f18e224c4a070c0f11cce03d436686c72079022e27a808a80c7494c0318f028007040400140b1814e0eaa001c0b1000603820a9c1530045045e3a886ec809f045c4d0404dac1201340278dc4818f031cb6e41e5837206660cc844b088a3c9a0dccaeb02ea05e452f4191832221445ed419d834606f452d8e9c82fb1aec36986c70d9a3dcc7b8910d1edd045e0b281a681171554045808f022e04e20acc57d003d02be45d82f30341000e05780b90005048e11c80af1899044e0a98bbe81b33bb406c8ef682131074b03938a81e3056466086b10d6e4352073cd710d6a35ba06fd033269a408a06cc4411dc5034e8269057088636b2063c113018e3b840d78f28818f110422580c7035e3cb2062c07501bd02eea598c1481570ecc06c80e7055a0f2cad5408b811e13d409d407d95d6268456880738a0e0c62025c04b1551013e2228dd6809b114446e404780d60d8c39d945e804f007c01382cf008e1a140698aef0156012e3448af0808f0b041678027018a06e403e804b03da15f41e294971e621dd4a2a870702ca3efc440825d2e363acc64c8df9008e162c24b8e4a8097009c34297010e5a02f2023c17d183d009e0138409004e164406282cf0582011c6668f951f1a351409784f51c6e2b646548f8f2602149c2d595150971011e01394d7009613bc27a82c1059e351494b812f1c6e040403e81b9025a049c0238ad9089e32cc61e93010c2e362472886470b9d011e71b8d8b1c423a0c0238cb3009a3eda023ce371b16011c11c8c0d093e3f0c12d91cd16e101369738d0529120672025c0270b220b3c0808faf025e04b409384ef09ea363c7128e850096113c7e280c30f0d012e0238239181a127c7e5825b03cd009e16782c10d4a012c01380731f5d009e062804b0ade013c167808b183e013401382c10d4a363c11c80bb1e9e096c0788fca817711342fe408b809a0b0416786a501163ebc24c849b1f960974712408b80960b0416786a500e716a47dd404f89de01ca013c04d009615bc16082cf0d4a08e4094812306120424045813d024604a409781011f5e389474281e5004e126c04e8f170176013c6694109818a012c2b7812f00e604a4026858f05820b3c35293171f5e38947d1849b087e3032026c2c1059e1a940628f9480970b0416786a5018a08e40808f9519b204240268faf025e049c27a8fbb1b1e3a1468280471f46110c0258f61296a0d441aa825103cd013666c82c1047204040f28d8f089a012c7b09171296a0d441aa8fa304a201340f3d1cd1e9d012e0108239009601ec8e687b91e9e44c412c825b1c4a37bc7e541e5820204a4091805d1c4a3a14013849b013a02ec3e187c7235a21344608fc5267e45a40f2419b9e620e1a084c0c505820b3c3528f95037208e478b81e71f0a04240cd81272631079e08081af03623eec75f8d8f025e04a40918faf1c4a3a14013849b013a02ec3e187c7235a21344608fc51c7e4cfc0f2cf6127023e8a0cdc2c1059e1a9478b80c51f2a06e403e8109025e13d47dd8d8f0b561d5c0cd8fc5089e51540b2837714b5078e2319316818b07942da855303ca03140948035029a107a062c1e503c60b04062841f27d61a020f2c1e509de16ac22d41e589de13d409781b903ca45dc0c541e589de13d409781e3037201f420f803f244e069c1a7841d1cfa538a0f1c1e3024e13bc27a918b03ee0e8438741e3a412177a0efcdcf084a107401f8553034d074e7558ebb1e12358475680d511410726682923302f506fe2a991b70d02108a0dcc07d134106a61cb91c082f705ec60991db1b65067e78a819f1b1903f664d80fc833f06b475e419d9e2606b475d419b9e2e06b475f41999e663cbc21f8f2a8327359c6b5844b1add0646428817314f5) (q (ReplayFast.packedGroup 6 0x28240f940098006007c00389a109e6010c798857d28aa2bac0d1816501323c240888ca502f205d41b68a4a800f02dc4d080430006007ca478f3102ae154c04c8009038a0194062864f00a200ac003887f122100ae0b289a1005618bc0de807510ed0146021801f0012523c05b80cf02ae01942a98f3102ca031405d864f0afa046c0e280991342006431887510e961b9ca89877305e60e6c81495df00a2001c02f40c5803e006408b9312816f006433a81fb0dd9019600f8553003202da004c01f02ae154c2be8019001216cc03280b7883a581c9b39312815f2f4c5668ae1156a265450d408191ea243420b891080130204001801f03d2068c02181570aa60264a478f310afa16cc0b280651342033c7848009031d0206001801f03d2010ca478f3110fa59a44d081a3019e05940048ae9156e2b943ec8ac280d3059406789a10346296c0de81231bed010e00f84f90b6a000c00f8f310afa010c9b183bf070d010e001801f0aa613e40f48f310afa006402191a70ee604243a8806900ff007c03ccf3102c901a600f84f90dea0b444d0810f0346523c7df8069001259240ce843501a901a60c8818f1d41010e001801f0aa613e40f4810f0346523c7988019075a0efc0b280430dda1bd433a96070ed60b244d0875b25a652cc0348fbf00f200240c8818f1fc901e6b24843503a501a60b281a306c202040ce4043803e0e6431887510e964c4ca8987050ada0432004cfbf03720022011c175264100267518ea68007000c337866319ea007c2be80230012535402180790c621d443ab95130ee60bc41cb835b06ba01a405740798006007c33a80430aa6581c00484f929aa07a4011807f0392007c004880729aa13e40f480230086154c001867700321bd416486751342487c3278205154a2b3403c8a9280ff002400f880729aa059400480030cee201c00f84f900321bd4164866f0cc633d42be8043008e45c433a85532c0e52cca6a89a103d2487c03f8081037a06d41dc83b3164902060cc8081035e091a03fc0090006007c27c80190dea0b24337866319ea15f4021804722e219d42a9960729aa26849b1807f01570554040c0c7019901fe1d68009000619dc403801f09f2006437a82c90cde198c67a857d0086011c8b88553296607a4a6a81bd0369011e432807e80870024a41801e8013000c3378663003e010c04086750cee033c0118cf5100e16ec00c804700120dec1698051241603ec04c8d5e80131d842a9854928620022023c0030cde198c00f8043008e02062ab8280808f0f94021801f0afa000c337866319ea19dc33a880701021ba416381e9241616d42d9800926c615b41cc85b92a2603d410f8047086902060018675008619dc00f857d100e006437a920b28aa44f404c88010429010e00f857d00061b9431895130b7215b42d94023803e15f4001866f0cc633d433b8675100e00642c98651021e0f9c0b280cf004618ec37286312b4e39f42d6951301761d443ab82f32ae25e9c3b98d3d073640a2011c0030cea007c32889a1100e059408781c50cee006402195df05a61bd468f913d01323efc0678ecb1bfa3b1c0118d6280a3059431780aa8087014400f810f000619d433b80cf100e19440b283e70b2615f4337866319ea006402186f51a3e44f405d80810ee650ec05b408180860764001866f0cc633d400c870b0ed6544c14d82330101010e00188070cee52cc00f810f0cea033c328816507ce164c2be866f0cc633d400c86e90b5a154c9b192552c0e010c05b834b051a07e205bc39b07ce219406b82a28157033caef82d31da23b347678dfd0ef6175a028c01f021e000c33a86770ca2201c0e2866f0cc633d43b085530a920026575875b0e0e193c004820e8057033c6ff8d651db63b4c011c44f0245002604c80cf134205940038fbf1bfe359403a8122800f001c55b84a11569001e1b68acd152221545674003900e16ec00c80230006523c2f18275197a51bc2b48cff19ea001c004836506fa05940748ec31d7e00043bd80ab01b5001e00c8023000632f4104946f0ad233fc2e786310dda220467a8761291e178c40380b702ca03a4003402383e20064164801f02b213e498987750dda1d4c0114003841207c44038019000659a4aa291a703f60e641cb839b0dda4e9c27684e90b9e00240db8e3902ca03a402880c51ac1000e0a987750afa085c0158711003208343768807000602dc1404153842e082401587110b9e006410686ed03e2201c1cc8397077e1db40db800305a603d410f84f3008e515421a4003819e00240018152836f06dc169402b8032083437680cf100e4c4c004800302a60df4015415382ca054a10bc159003e00643ba820d0dda201c2798216842b05940678214842f171420e839b0c9a15bc2e480cf0b6215242ab843302ca026410ac9a119523efc0918df8841f5dfc486420d841207c400c86370dd618c42e7943105a6007c7a1857d262619343a885ae84131c2c2dc85670edd07c60f8801e83f718c431b80191fe2469c385839b137507c600c86ef0c6218dc2be93130eea1c2c3a8839b0b9e19340f2c56f0b61008e3a8874507320e5c8ef400793423ac4003836d0045054e6fc80e982a6056c07440198032007a0f0d059246100660fd85b500321b643a893128033155c2a981fb03d2523c798857d0d56) (ReplayFast.packedGroup 6 0x5ec01a841f084615ec2e385c30cb24a9c0ad874302d105ee0e5801f0382071c0bd8e870e922bac61f947682f7072c0ae817b02c20e0c28d809e82bb007c0e081cb038e057457585b508d6117cbbc87491d0d05ee00f81cb02f611dc2da417b803e07040e5874d02f616c461f931502d105ee2c7966502d35de457541619f6e3e7408b8f8e82bb163c2da920708be464a0adc58f0a7e159c2d841538ad207920a7cad312220ac4551407b887a01ea0a5c44f15b105262698ad88287137c56c4137889a2b6209ac44b15b1048e2248ad88237110c56c411788822b62088c43f15b104362288ad880db5dd403641098f264882078c10d003d03ae29b814881d304d400f40e186d60c9206ec36d06d62ac206ccfdf133503562e485c3004a1a0a00ac137002a058a052c2d5004e0b6a051c2b5055e2a32043c5ab0b524f4a03cc64b0af101b60368e590aa601e4043804d89020134273867e810f3d6c10c876080f308643b1406d843201b41ef8cb500f101d650f80dd155101b631a863b013602f416b405f80ea2b62027c6f101c225da01ec61f00da163c21d4025803e017c27a803d004a51e498b4025803e00942ab805f003e00f427a804f29124a32027c3c502b200943b98751003e017c27789a1078a13d401e804f15b2021c0aa8eb308823ad2043c1551d75009602f803d024a04ac00f8027014a0354012859323160f9c91a4025814a00f406a8c91003e017c64783c509de13d40278125025603c456c948f02b2009c11c80ff0ade0c243ba877301b2020c0e3814702ba45bc09e8143010e028c1d0822d01d63d14ba58bf5081e395480e8e951fee41ac7f180251c59036600f80790149035600f815929a1029600f9479003e017c01e8c8f078a13bc27a804f024a03c456c948f02b208e43ba87730b6215b42b780a50356051c06a81c1030e03a4116825526365d2c68580a301d62fd406c8745219a103c8298e951fee41ac7f18ee70606014c30440d981b2056c55940e9807a017c00f8159078a1dd40138f31010d0356041808903a2052c07440a581aa007c02f84ef134200f40ac83c50ee613d40278ad9241a1d4c05240d5803e017c01e81590b62164c27a81e0814b055406c404f806a033a01ec0a501aa007c1e281090b26043c01e8f310426013a087c1d7034e2682084c159003e16c4052c0f501aa007c02f84ef02b2009c1e285a90eea1dcc327866b00de02942bc91a10a5614440a281cd020f01444d040f5a8f2007a06ac01f01ea525a01ec027007a035417240f582b2007c02f84f5078a13bc08480f5020e163c56c8f310ea641e421a942d013e0026a448008820f056400f80f50b6103fe215801e81f3073c00440f582b20f149b140a58962123c052813081e3007c02f84f509de056401383c5201a026c89a83a118e603a407880c128e644d41ee900d038a2b644d093630b62163c0d1818b063a05840098435256903c61e2805f003e4034013809b226a0e840749453038a098c098831b026e4dd2074c0270256102c13140df9f5e5ba47b540db801e004c04b40c7818e2b6206bc1ed02ea5c6a00ac015002603fa06ac0270182455c09b40aba366007a02fc01f078a056402f93630b69012e0258aee80bf007c79894a9110226840f49497197a02f402f87510b69017e0ef81ab02ca02ac30d87610aa62b6498b8fbf00bd02ae0d5816501562b642a9847a81a7134456c40cfa50a05fc21040cd95b2339c7cc40c781a653c46d4844720950136241804d15b1031607c8422817701ac94040b799522b62057d447003d01a623f817b15b1019683c8ad880b3103c56c401980321b243608f6e80333ddc3628fc8800f155c0019473070a321480694cb28e2009c86387110c7a4bda001c01f0afa001c2ab8019000618c43a6875326261dcc3729513020e16b2015c4330b9617240154043883a581c0784003800e00641c2805900ca000c00f857d0aae5354328948f1e621964a2a8aeb013e010c9898711083a39fc06781231c3d010e00f85b5227a39fc057401980b20194001801f0afa001c2ab94d50ca2523c79880190cb251542da8043252a1d8c3b0871128be1ef420e80690dd2189c57580af20f2037ca66829d01ee3f82034c01f000e010ca6a948f0032321437782d30006007c2be877507360e5c003855700864a54a2a86590ec21ef403294d50ca23cc400c82a301ee46ec0b48fe08087007c00385570afa16c42b785b5003218dc31886e50afa010a02cc06508aa007a021d3130eea1c2c1cd8c38800f007c9058003003e15f400380b7201a1d54021948f2cd21d243a981c51e620c7ca2a8099034601a402c912f20f102de0038003016b066c00f4065a416007a02fc19300be3b842288ee480bf113c2268ef080b3059402c805f1dee35b42278ee280bf033c4d0862f00ea053c6ef8d5d1af60cf40d24059819e05940de81231c0900ae21a801100265e2a004c18b1341001e003801f09da15f4015800900be016422d8f3102ca26842798043291e0264028914d0429017e001801f0afa006437286310dd61dd41cb80b480b3001c00f8f31008613cc0fe402b800e007c64286e901350026004801f1e620594001801f0b26076400384ed134213cc021857d28aa16c401580511a1e34541cb87750ee6198c39040519e121c5c088402b80b2)))) (q (q (ReplayFast.packedGroup 6 0x54400f4263a8ee007a130ce23003d02f605e801e816702cc00f425da542007a12dd701003d07be0f7801e805b00b400f4259a9b6007a12bd071003d0956634801e84a75d6400f4251ae96007a127d0fb003d09367a6801e84975d8400f4249acc6007a123cddd003d090e806801e848352a400f423f9912007a11ed569003d08eea53801e8473525c00f4237a8aa007a11acc8f003d08cea3d801e84634c6400f41f783ee007a117d209003d08ae8c2801e8453163c00f42278b52007a112c54b003d088e2a4801e843f155400f421d8b22007a10dc593003d0866277801e842b13b400f421389ce007a0e3c5b3003d04062d8801e81cb16ac00f409d8af6007a04bc1c71801014e00f80972646056c0478089000e3e740298fa9037e04447c74053803e001c7b684f91fce04ac029841b190645447dc8e11042a3eda029c01f1c3e3a0404e8f9d00a6001c7b6810102c2084c0e98fbb04f203943e588a3111e3ee410bc0d505790856133885c8427007c003810102c23a0470c809b03a602747ca82790c0622f45548aef15a23d6415a9725043a2a5a04bc01f2646023c04480830b6a007c00384f91fce04ac974913f254e148c06a80971cf238441338a8c83c3188c0f081230296404a107d0170296368a082c01f29ae007c2bd860d02090836106820f1ba604d46f3420f829604dc858420da10a36fc0869074839f196400f40dd8aa6007a06cc0dd01b1050e0a181cf12d5019624080648413185c033c437000e018403342059b123e7408d8f8e83fb001c7bb41fba61e04ee0038035027507e60888d76839f034c0a18976836f073c0db413b807604ea0f8c007024a104a0f6cd810eae36220f4d027022e407a0f2c4f9003d02c6003809a80f302c403c40efa10e03bc6f441778d9205da0ced5e11221037606e819c83c336746cf81171b49077e8048d9b0246403a065c0cb2ace06820a3c01f028e11dc36f81d38c1a18f49fb80e3013d051e9748147031313d400f41479f263f0c08b8fa0812f4a9c2e1931700c200cca128211012e06242a58153028d06ee83d90bf022e42520a1c1430292307a070c0e11f1903c60789014836f06dc83b41958d66433a0bbc6b31fa504263bd8f5681e3368408d902081c3361c08d8f9a813f5c040598d44804f360c2ee8f8a804329ac0b98bcc800f001c1d98003023e03841e680f50042027c013801f054a4c741fb87e106820dac41f8bbf16262e6c0848c691785038608f800701ea008404f80f1004e007c1528a3314a603841a08a6118d21d9a0b8cd83026a362a097cd6f115635a2093ceb71d7604346b0410f824e043c09b81351b61049e8268dad02964172087cda9021a4142077c11b213d033e79981371e55030e02c8f8c8043000c01040ad8eae2292010c021000f001c56840218042314404f4021823e008203dc11b1e59008606180f1013e0554013801f07664c941a287e1107e00845df8a29149604246348a568043007c04f93250fc621b4a758707292a1f743f287b11026141c18c83b3019e193c0788027054a04041b68341072234840dd838f071a0f3c0b8817700420c2c508824d015a5d343ce87b711a601ec077814b0daa1a149028a24819f027c00f857d26261dd438383ad29d621bc3f4931c813f007c04f85571341027e00f94c1013d030e078800714d1027e00f89a1013e0454061815709ea04bc27c8127032a043c06741c9a27e074a067c007014a007c64780cf117e010c03240cf87ca074c03284210392033a0e9d45f260250b4890410f801610d4032803f06fa043a061c01f0b6a007c00384f5025e13e409380c3014a0f94634837d27ee0a14151821f0c7a179c0c641cf839e04442ee8dc0839f372c09b906e839b04d40a58dd0822b04cc4d0409f803e26842ab801f28f2027a055d1cf00ed027e055801f0086007c4d081150156055c09784f9013e15f40328753132e18f406a876e813f0e0c04f41cb9b2a3e6408d8fa6816302c42bc411581ea04544d041c9873622c41514115803e155c078811f295204bc0ea8115021d03c600f859301e202bc00380a4838f034c5fa41c19f323ed40888fa6837f4fac637813a837306e40df8f9102223e7a0dfc13511563e2a0dec0991a3906e67cd8f8d022e3eaa0dbcdd5023642420dac099016d06968199017022e408a0cec0d9157e0da4559419b9b7e04446e4417ba0ea423c08d8dd2814302840bd41999f56052c7c641938202364c0a7417f80b22fd20bdc4ab091d04b62a883568253002c211408b8116586a074d3172e8204e205ccf851b1e06c478b4007803e001c013887d023e51e4a1880b9158a2ae45758af1186a2a5a05cc01f201a50c4a3c887d05a251f43a38be3185a0c54614400785a2007c162800728f607a4a54887d023e50c45c689c917262efc3ec8b66800f007c43e82c5155e05ec07482c5003e001c05c812909de2a9a094d00d0e2216d40a881bf22662a9a05cc01f058a04b40f4900d023e1c1c555977f153d001e00f977505a2009c24880d30172001c094812d03d24fac64290c7057a10cc034400781d2007cbba82d1058a009c0bf90c70afa0efc806870b023e51e4a18800723fe1d0c0b289a10346214c097818b26c601420bfcc85003d05ee1628027160105a62a9949882bb017c6b9415b82ba007c0e081cb06fa) (q (ReplayFast.packedGroup 6 0x1e60c48219000a10740128233000e00640a3406f80ce001c7b74025800e00140128233121e3f24033c1890432001420e823303ca001c037864f01aa0094066806703d21ae4053402584320094a79406f846606240038079015e051c0a981e10d9e01ba057c2330312001c36086c502a607a203cc233000e027c11980070013002486c86b9208d002636786b520890016003823303ca00144588079013e00242e18219031202bc06680b31f89033636786b5208a44f480e814b022e369c953902481671af4820903d0ef644f480c8059184102be03c8fc9000e08cc0f28005116201e404f85c3031202bc35c9047227a019c0f440af800e08cc0f28005116201e404f85c30312436489e8067014f422408b90a0813f027c05386ad0d8a4122053c09f21ae1acc821409f8d5e1b24360903e80f31794021c5e703cd00460b280508013079400288b10b8a171c1198009043206240038043227a107c008800f015e04aa021c0e300f2079400288b1008501e62e18066800b17142e181e5043a001404f878d072e05640b5404384660624003890f0199004673e878e800b0014072815300850016003818903ca351400280ed043200448ba809f00260fb410e85c70012029c021813123f20e941cd83a900f202be2948510814f44fc9808299075214ca002c18925ce0024003800503ca35141f680af0b8a171c10c8043013e09543a78133066202cc0928181091e029c9f941818b8e0024003800503124b9c02181e5013e1d3c6a280af02660cc4059822301ca08742bc80db0a2102ce09989a10446002410c80070262014463c80868087010c0f28d45031202cc0718160808707946a280af043a002410c8189000e39f46379177083e00340059175000a4b9c0c08579013e0394021833101f106060c48219083e003c2e380f50a21054e00481890411010e00482190312001c0218225083a107c2e385c5001e144409540678012062403340ef853a03ba095c22701ca0034005848f000a15e2077ce79171100de08d81ec80130624095822d001208a411380372cca081201bc009044e08b4095818901450026116812b031200dc07282050012028e6c48fb702963e3a004d1492766060400440a19bc2430c0a59080806f062401b80a10b92054c05182230865028e01b80a10b921714095822d03ca062431e80b680df01bc84f906f0296372a01cd097014641f201bc23701de00e4116812b03ca0624b328205006e3c14295403781de0624116812b2cca08140998189045a04ac0779665040a00e44d0875700a200dcb1740ef807215d4116812b0312040405b852d0181034636486c501dd030621984350b96004c288406f841e045c0918dc08073001c2bc806f0c9e0404003857900de079406880c10072337c6648cc30d9236ba068c207000e15e41ce83a903ba0864068826503b604cc0b1824504221d5c1ce83a71c69081e0038579073a0ea40ee821901a209940ed85eb040e4fbc0998245831215e4116812b01fa02da116c21903124faa107cde90236421a0f8cf0f03e23c32100c05914b907c60888f0a839b3b940868d66832f3f0c7d688ab1f4103f607e89a080633244303803107ce065c271408d811a3bc20d5cd791aea04d46be41a59bca07346de418da0b246a20b7c20f206503ce157890a812b3edc047cd8902463e72046ceeb022e3b82044c007262a091409c405380a6001c0ab84ff013a0224309860d0c1e17242e185cb014a0b740c281ef15d65de4047808d0409023e047815b21ee02541008cf88147046c6ed40898146014c12083850c26183400380f304d244544408088812b01743798094814708140298241070a028c0c680a9a776075a051c007006a056c7f093bb02dd023611693bf0c26183489e930f2796003400581a91a75022600382d7299e0f7c88d40538dd6055a019c22500a600cc0ab4053844a08a402e806104d6159c080403382b608947bf822502b6014c01881d1011a317c01981ab014644bc29d933f1e923ae47db8303233e1ff44178f5f01120002029c229044a014c04a845f014708947ce408f801a004404a408b813a077488c408986720dba042c00705b9010e041804300c9020e0ab80890146056c029967f03ca0864041808f045210d40038c01010a022c0b0408983ca028c0ad80530112023c7f38229043a15bc00f81870c7a184c30780a9000e0a7473c800115ee2e3438f8b668147056c0d280a3030f179c071875c8147001c0478219011206940f2801f042e06ec0ad967f1fce18f43098007053a028a054c12b0112023c7f3815b25fa0d7c0548187105906ee81b90350d5e40ea0d2c15b00a659fc044808f1fce079410c8083045210d410e80070376035420d9141034a09b40f880a3804a028a0f8c1e50432035400381f107ca432cb85868284db056c2f681208377056c0298089011e08640418229086a001c0dd81a5084217cc09041bb80a6023c10c8083045210d463781bb0d921b1486140a381462a441558aa283a7016460f401f83a6007a04fc09f003d0486090801e8087010c00f416982d2007a135d457003d09a6216801e8117022c00f403d807a007a036c06d003d0136026801e810f021c00f4267a92a007a0a9c153003d06160c2801e838b071400f410b8216007a09fc13f003d05360a6801e82a3) (ReplayFast.packedGroup 6 0x4f4425e40ab813a1234127963102c9019e01d821b00ee0374033407781ba02ac73e406784360f9c03e81f4807704cc05c809701ba4f2c11180c5007600d401f905901ee57f403380771d6a35842ee8eb680cf037409980671341031606e84232a8a107a05cc01101ba001c09d80c50011007600e81332b7203749e5822303b2068c1ce83a7064e32b464b8cc32e46332a058caeb195a057c667401d873a076406e8223026602c482c801c81630e741d183a706ba1d1c133409784460374057401181ba088c05c80af020a02c404d80970022037407180ce820b02e4076c22301ba5992071c0b90162026c04b80110266088c4d080dd0486047c3a8810f035e06c40718f2501d3359c09a8d6e81c7059c21a40b98162026c00880b901c601a203dc0e91e5201ec6bc40e981d2177409b8f26817302e4071c751048502e606e93cb0162026c04b80110266268403393bb02ca47541dd92028047043c067835f041a008c19d8a16813704cc06e8098812f04cc06e80970136001c04c40978266004406e82230006026c05c800702ca025c04e81c70436035ea1881a280230efc00840c99d663ad408d8d60802300441118133080a518c1f081a28173088c09994b705ea068a008c1331342037405c800507be101404c83bb002102e600280dd000613fc07281331342035c05c960104561cb4a5f816524d23514ac983bd00a246dc06484c88173088c06e82470006001409980b91341035e1238003000a04cc11189a101ba094c05cc0990d4a02e406b815d1fa9023677a8ef10d9e3b22033c08d00cd027e071809f20ae043482d409f8246177482e408d811a3c940d681b30bba3c8a046c06701c63c940d78d7d115635da03ec22300f9019e033809f1dde1774778407d811a03b40999431081a01f204bc9a10286025c6c340eb8af24b1c075875a813f019c04f810d1dd503c616e820b014903be12a80ed844603bc0a880ec81df023404e841f02663fb2076c0ed011a04cc7f6972a81db023401d93eb0846171c295822301de12f410d80ec81df0764076c1330345023668281b880e701cc04640cf8356033c0a5810d1e5103a60fc8d7481c736b46d588ab1b61037e10d81c6814f001400380a701e1033600280071ed63da40888f66804f009c08881371b09018603080cc81ab3de40888f7a81a30cac19683c1284d03360028007262a4b7c37a40b38bc202ae04e81c6814f029c08881371b3d029e6ce85dd2025025e75b81b31ef901de056862e8037006c6c68077012d00a6072822722ee00fc253848b0af2171c0148145044a144204bcfa102463f0a03bcfb900ab1d440f3404981ca089c20f841d001a171c2e2852b287900a601f962e8037006c0148d8d02963f0a014cfb90446599200dc097005201247c98077227e401c66b90bf0166341490c8f3d1f9a0cf402a88051012453c3eb80af0a3608a4293927f097a4f2c7808e6f1fde323400d85d10b86080c21b82f702cd01de03b8f92812f10a47c940778bd204a48a44029805201266dd8dd9044602ba014cf931f7202bc014810d19ae14c402480971f5901268bb819e8053043402490a5005222fc800942d28be0d5cba08f371f9a12d474c8055015639a2014c10d00924294214913f20022f5473482290a36335c04e84a70af214cc29a8fcd1e6e0cf402a880910161f5c3df927f00ee3be474c803f00524872024c10d19ae029c04b80b3015e146c297853127963f3479a8f472cb644fc02485d91ff60cf402a88051012453c3eb820324fe060c17b8ef3027a458a057c435015e10ca059c225047a10d4057c5c30251029e09689a0812f039411384a70af2149c060407380e622ac09a8ede80e73bbc0888ee480cf04bc6b54043804a026200cc00724a900560bd819b026e17748364009801200540028007004a088c07481c103721d5c00c8043012e019c9cb4043800a074c7c64019804a0014003822301d200240dc874b00021d5c0e08015013a041412e80431f5e3dac7be877b1c81002600a8005000e00240df4015800a001c012822301d2005409d81fb02d200640cb4015804a088c002800701d2070400a80730da6025c0338f6680e700140dc8007003e037a00ac005000e009411180e90372041400a80de808730040028007004a088c07481331342010c60f8067001207040dc8757272d0026002809d04ba001c012822301d204ec0b4842300120532033c025000a001c2068111038206e49cc87571ef5010e614805900e500560028007004a088c074809d04ba05f40e04009801200bc08e88b1004a001c09992d901dd00260218005000e04e4458800900d206fc125806728a601e44d0801528b2044c093409f824622ac6b54079800a0902033c00500ce09044d04067800a01a4033823b000e10340048c2900e63002037d3152ef1019e04e93ea804b00140ab400980f2027c004400583ca0624012801f000a079410c8189042e0092002c02503120864002841d0466001c033806f014e411c80d875701363e0c0bf40a780de08cc00380a70d5e3dca053c1fd00df08cc0bb82331f961af47e740678376019c86486bd2189019e3648194804b08cc0038067004a01bc0a98079814e027c81e406f804a019c0c48219000a1074119800700de029c03c80d11bc6420c08d909c814f027c86a86bd21a5))) (q (ReplayFast.packedGroup 6 0x10141ef8075143e04645624021801e020c48b400f870a0084011813f001d00861c280208047008c001838528e6061c0eb81d500da014c31e40238046117412040238c2204fc21c81c28043075c03681d4803303e40ad81d0800b000c00284fe802f001c0514015813a08da008c0070049003e3b0876328be02a4032400d817e311a004c157000f000c00480070eaa1d5c06e8115023e079c016800d1f7e17bc8db8126801b001c016811500121d5c06e8223001a003c0f1815500e5003e007815501d1003e038813702aa0732006c00700121d5c06e8199022a001c3aa802d00121d5c06e800f0032042c0068155011900360068007005a047c0ac80090e9e1d5c06e8223022601cc75388bf008e00ea007c1a51b6a144c6b5400d8012001c3ab80dd00f90026003875503ce04cc11180dd044e0394004800703c6003421a800b0866170c21180c10eae12a40078578801b10d4005802b03ba076c07e9489002d002600280dd0266026400387550eae037405b913d03cd001e06e8133001a00240028007036a088c06e813303c6341421a9489020d003e66a8ccd022e052c66781e31879001e013801504460374b32800d000e3e8c7ca811b1b1d001e004874b004e008c007801504b603740038011000a085409989a11faa008402f86bd1afe220416c4027804e0022011c22301ba0024b328005001a04cc04c81ca803b03ec73d81091ee5003e06e800700120854782874b002a088c06e8007001259943a88133001e007425481e68043396c000400f844603740048005026615cc2ba852b0a22021c00780130126041a00ec227000a02742bc808b03b20e8c0ed83a90162444ca1581a0802b03740038009042a007a004c115000e027411180090266005406f81a2802b000c00a801d0c2603740068007057a02ca00ec0150e961d44003801d06b60e649ed401d802a1d44003839727b5002600e80dd02660264003800d00120544b644009800e005400e822301ba59943a58751013a00340088133005e4b640e3800906be15b42f086651a62036406a8f7c803b088c06e80152cca003401680c700f606c40d78f251ad204446b34015801a037400a80691a0a033c0118114802b003406e822303c606e2003c00d01ba088c09989a1000e00c4010801501ca00740f18023821e06c40b88d86802b001c11181e3002a089c0188021000e04cc4d080dd044600ac66581b11879005600380dd0446517c01180290062008406e8223000e22fc09989a1001a005402081d9043600aa020c10f03620d7c0c8803b01a601646da403b82062f9c0b98a868047037c014803100420374111800702662684006945f117e0d7c0c8803b00c2008a01dcaeb18d60524061403784724a640f3403181ba3414003401d81ba088c00388bf0e960d7c8b293150266268400880e529120224784801d1e490086111802101ba5994003402981da001a010c007001a03741118015019e089c0728cad00550056003822303c5001e06e8029000e00340f8803102662684111801515d61d2c006802d008100560108029000e04cc4d080dd0446005401b826107ce1c9401d8f7a806f088c018874b0ea2001c09989a101ba00dc02c8190802b04cc4d080dd02ea05e4024820100620374008800d02662684014874b0042013c06381b7002a06c41fa851f014e00746e1404f806204cc3a58751000e004406e80db04c24ec4000839f0a3e034406c8f7a809300c43a58751000e00da020c0410a3e412c0d78ede808341540d78ee8804300a408580310e961d44003813313420044010803719490086018874b0ea2001c09989a10022088c010803784e2099a018c029001a03740dc4029800a037400184fe800f00b4014813301ba00344d08007004e02dc3a880c9036636442898d82805303740068007004e02dc7bc80371ef5009e002809a800f04cc06e80270132009c11180071922086c01840078266268400680dd000e0554014403b82223df2014ced71da6044476a4007800e009c01d8f6b001a004406e813303723adc9bc81c1015a00a201dc027001a004406e8133037203349bc81c1015a0fd42178eb502223aca016c13300fd009e06e800d004e037400680e080530fd4217401d831e05240ce400d803a03741118133005a44f4014800d0076012402a8040809326846378050808300b40728227003a088c25385790082003c28894bb0dfa1d6a020c0dd00ad00ee072822720b2108c20f85c7094e0102006c02d01ca089c00e80dd044600341f381f50076012425380ea8077039411380dd1cfa17a410a84a70af23b04295400d805a089c00280dd044604cc006804f261d003609980dd005a0014113803b17aa44f404b93cb0022088c02d8063001a002c7f6977c80c700b407280dd044604cc21190fd083e1d6c25385c12216494c031944880b743e411881f704920e7c0d48fed0bea577c16980d903bd00ee01a805a805b037401d821b00ee00b40779252805b04cc111803b00ce086c05c802d009f3fb40f981f507d64fa2016c1330446037400e803b0156019c10d80770172025c9e58011084643f4a4c841f065a00b406288b1013e4afc42381a905b206f4027409f8126036404f40c5813a171c10d84af097a34d4295851107d655f40f940ab84364f2c01f93bb22ee108ca4c85c70156) (q (ReplayFast.packedGroup 5 0x2b44883883d21e207ac0b6800c8017000c600800504522bac1ed8003228a047c5a28bbf044208e2002c00500062bba002c79315a1000608f80011342001c1148165000a004410d8003000200f44d0800704522bac0d1832f00d63d6c05d942d087618d40ab824d0ec2117c065834901e2357c04040058316483498b845f000900064d080070002002408f800b03ce05940c5841b1d0d002e1148aeb0002001c00497790e8a26843a4920d0006086c0118015009900060038157002208a410d9059233a005c001832f03462684003821d0426004c00581a700ca0d3c1a5875300023f0411c8037010a0a74300801c801708a410d800a8027001c109801323da1d641a78762802f0044114821b20b2001c0c68205000e4c3c04a40158022047c42c401388d239f2005c0110122097a002c22f0016001400c80070129002e0088026800b005c00180050032001c02180210016005400980b4802b02940b78193003d004eba081c88017008400b800500320e041bd9741047e068c0038043014200940019301086a004c005801500be35ec01d81631f7e039a010c005015d005e002801902b610cc21a85c30016108c00b401f802225dc079814e800b0014004401b800e03fa00cc7530006006430882bd03cd00663a68007030a2bacbbc8011000e1d3400c81850006056c1be815709fe027412b86f3261e081200cc01100421d340038003001213fc00f825b002a00a44d0805f0002006c00c827b0071006e0088001003e096c27f84b3003500a60038de100be268200ac011122d001600a8004804f056c04c4025801e2682011c007004a13fc04e8101043a008c0138029006a0252014c007004643f421181210eb20df42e04027800e2bac011913d1342009c01a803f20b2062a013c0251f6e3f047dc808f0d822a0c049817500ba3c42011c00702c1006e00d8ddb1bc21abc72d40218022026200cc0152cc90036006800704690036006800f15a21e4c578400d801a03d4575400d801a006400381d48033003c1b2837d2caa287c26c8ac4801b01e4013802300420024109845f02b6003412c821f1efe3f04007800315a2056408f8ab906ce006416e814103fe2b2200cc3f51ed9003610f8aeb1efe3f04bbc80190c2a003c00180bd023e2b4497582dd001a0fd470a4027800e01e40ad811f299a0742010c07902b2073c0018007020209440118027000e03ec007800302b6055c0528aeb0042496c73c80290056243c556402b88ee0112014c00300963f4a013c15903dd008e112803304c6109c218402180de1d82007c00704820084a3982a5001e056c03884cd01fe532c1df81c50b02) (ReplayFast.packedGroup 3 0xd822915d608a4000800f0436035c00194310001000e00880030002009410d8c6b000e3c42001c009044e0004012800f0006017c0218d88800700040018229001e086c06b80010012089c012800f00fe4832001c009044e08a4000800f04360dec1c081a30006117cbbc87490485000e10d8001001e08a40d18009044e00940b2818a80030044000821b1206000410d8a6900060014000821b05720ecc00593af107e1f8408f952d14a1002e10e821b00022a12001c21b0006000454140058002000c10d8a830436000410e80050f262a12002c001043629a2000c21d15e2004448b83db0002086c2c080050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41712 : (runProg 6 (evenMask 217) (s41712,get4 s41712 0) p41712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h44 h62 h80 h84 h103 h106 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have u42 := (R (R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103) u106 106)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have good : Claims4 f s41712 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R Z7613 u44 44),(R u1 Z3 1)⟩,⟨(R (R Z906 u17 17) u20 20),Z5028,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1653 u80 80),(R (R Z5728 u39 39) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2579 49),Z6908,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3741,(R (R Z7753 u44 44) u128 128),(R Z167 u20 20)⟩,⟨Z1170,(R (R Z5286 u39 39) u103 103),Z1170,Z1170⟩,⟨Z1868,Z6114,Z1868,Z1868⟩,⟨(R u126 Z2780 126),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z353,Z4775,Z353,Z353⟩,⟨Z1318,(R (R Z5423 u39 39) u103 103),Z1318,Z1318⟩,⟨(R Z2080 u103 103),(R Z6422 u44 44),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u113 Z2933 113),Z7278,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,Z4923,Z531,Z531⟩,⟨(R u124 Z1452 124),Z5553,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2382,(R (R Z6782 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3235,(R (R Z7438 u16 16) u80 80),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3559,Z7652,(R u1 Z39 1)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5202 u20 20) u84 84),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1761 u97 97),(R (R Z5795 u39 39) u103 103),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2626,(R (R Z6940 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z227 65),Z3800,(R Z7793 u128 128),(R u65 Z227 65)⟩,⟨Z1199,(R (R Z5328 u20 20) u84 84),Z1199,Z1199⟩,⟨(R Z1946 u46 46),Z6194,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2835,Z7177,Z2835,Z2835⟩⟩,⟨⟨Z383,Z4800,Z383,Z383⟩,⟨Z1351,Z5450,Z1351,Z1351⟩,⟨(R Z2210 u44 44),Z6518,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3019,Z7341,Z3019,Z3019⟩⟩,⟨⟨Z560,(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103),Z560,Z560⟩,⟨(R u93 Z1490 93),Z5598,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z6821,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3319,(R (R Z7456 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,Z7676,(R u65 Z71 65)⟩,⟨Z1108,Z5226,Z1108,Z1108⟩,⟨Z1821,Z5978,Z1821,Z1821⟩,⟨(R u113 Z2708 113),Z6973,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z285,Z3868,(R Z7819 u44 44),Z285⟩,⟨Z1230,(R (R Z5353 u20 20) u84 84),Z1230,Z1230⟩,⟨Z1971,Z6278,Z1971,Z1971⟩,⟨Z2851,(R (R Z7200 u16 16) u80 80),Z2851,Z2851⟩⟩,⟨⟨(R u65 Z434 65),Z4825,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,Z5480,Z1383,Z1383⟩,⟨Z2238,(R Z6602 u44 44),Z2238,Z2238⟩,⟨Z3045,(R (R Z7400 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z599,Z4969,Z599,Z599⟩,⟨(R u93 Z1531 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6847 u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3359,(R (R (R (R Z7473 u16 16) u44 44) u80 80) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3675,(R Z7714 u44 44),(R u65 Z118 65)⟩,⟨Z1140,Z5252,Z1140,Z1140⟩,⟨Z1852,Z6050,Z1852,Z1852⟩,⟨(R Z2760 u62 62),Z7012,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z317,Z4737,Z317,Z317⟩,⟨(R u29 Z1255 29),(R (R Z5381 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2050,(R (R (R Z6347 u16 16) u80 80) u128 128),Z2050,Z2050⟩,⟨Z2873,Z7249,Z2873,Z2873⟩⟩,⟨⟨(R Z506 u78 78),Z4858,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1411,Z5523,Z1411,Z1411⟩,⟨(R u45 Z2306 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7419 u16 16) u80 80),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4993,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1582 93),(R (R Z5681 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2531 49),(R (R Z6868 u44 44) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3452,Z7525,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3503,Z7634,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z928,(R (R Z5035 u39 39) u103 103),Z928,Z928⟩,⟨(R (R Z1657 u80 80) u128 128),Z5746,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2590 49),(R Z6916 u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z178,Z3760,(R Z7765 u128 128),Z178⟩,⟨Z1178,Z5302,Z1178,Z1178⟩,⟨(R u45 Z1880 45),Z6134,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2796,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2796,Z2796⟩⟩,⟨⟨Z359,(R (R Z4784 u20 20) u84 84),Z359,Z359⟩,⟨Z1327,Z5431,Z1327,Z1327⟩,⟨(R u45 (R u42 Z2090 42) 45),Z6442,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7296 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z542,Z4928,Z542,Z542⟩,⟨(R u29 Z1468 29),(R (R Z5562 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R (R Z7443 u16 16) u80 80) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R Z7660 u44 44),(R u1 Z43 1)⟩,⟨(R Z988 u81 81),Z5209,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z5824 u39 39) u103 103),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R Z2651 u20 20),(R (R (R Z6945 u16 16) u80 80) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z244,Z3821,(R Z7800 u44 44),Z244⟩,⟨Z1204,(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),Z1204,Z1204⟩,⟨Z1953,Z6210,Z1953,Z1953⟩,⟨(R Z2839 u103 103),Z7182,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z391,Z4804,Z391,Z391⟩,⟨Z1355,(R (R Z5456 u39 39) u103 103),Z1355,Z1355⟩,⟨Z2218,Z6546,Z2218,Z2218⟩,⟨(R u124 Z3028 124),Z7354,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z564,Z4952,Z564,Z564⟩,⟨(R u93 Z1496 93),Z5604,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2466,Z6829,Z2466,Z2466⟩,⟨Z3325,(R (R (R Z7461 u16 16) u44 44) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,(R Z7684 u128 128),(R u1 Z90 1)⟩,⟨Z1116,Z5234,Z1116,Z1116⟩,⟨Z1828,Z5998,Z1828,Z1828⟩,⟨(R u113 Z2720 113),Z6982,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3882,(R (R Z7826 u44 44) u128 128),(R Z294 u78 78)⟩,⟨Z1237,(R (R Z5359 u20 20) u84 84),Z1237,Z1237⟩,⟨Z1975,(R (R Z6302 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2855,Z7230,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4830 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,Z5495,Z1392,Z1392⟩,⟨(R u124 Z2274 124),(R Z6626 u128 128),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3082 124),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z606,Z4975,Z606,Z606⟩,⟨(R u29 Z1554 29),Z5654,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z6854,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3382,(R (R (R Z7478 u16 16) u80 80) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3691,Z7735,(R u65 Z128 65)⟩,⟨Z1145,(R (R Z5260 u39 39) u103 103),Z1145,Z1145⟩,⟨Z1856,Z6066,Z1856,Z1856⟩,⟨(R u126 Z2768 126),(R Z7017 u44 44),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z329,Z4741,Z329,Z329⟩,⟨(R u93 Z1281 93),(R (R Z5389 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2068,Z6362,Z2068,Z2068⟩,⟨Z2882,Z7255,Z2882,Z2882⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4867,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1416,Z5531,Z1416,Z1416⟩,⟨(R u109 Z2315 109),Z6755,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u126 Z3201 126),(R (R Z7425 u16 16) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5001,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1592 93),Z5697,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2551 113),(R Z6873 u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3458,(R Z7547 u44 44),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,Z7641,(R u65 Z24 65)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5193 u20 20) u84 84),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u42 Z1729 42),Z5757,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2604 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3764,(R Z7775 u128 128),(R Z188 u84 84)⟩,⟨Z1184,(R (R Z5316 u20 20) u84 84),Z1184,Z1184⟩,⟨Z1924,Z6154,Z1924,Z1924⟩,⟨Z2815,Z7092,Z2815,Z2815⟩⟩,⟨⟨Z366,(R (R Z4788 u20 20) u84 84),Z366,Z366⟩,⟨Z1341,(R (R Z5435 u39 39) u103 103),Z1341,Z1341⟩,⟨(R (R Z2133 u97 97) u106 106),Z6462,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z546,Z4936,Z546,Z546⟩,⟨(R u29 Z1476 29),Z5580,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2411 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3272,(R (R Z7447 u16 16) u80 80),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R Z7666 u128 128),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1811,Z5907,Z1811,Z1811⟩,⟨(R u124 Z2659 124),Z6953,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u14 Z262 14),Z3829,Z7806,(R u14 Z262 14)⟩,⟨Z1211,(R (R Z5340 u20 20) u84 84),Z1211,Z1211⟩,⟨Z1960,Z6238,Z1960,Z1960⟩,⟨Z2843,(R (R Z7191 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z400 u80 80),Z4813,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1359,Z5464,Z1359,Z1359⟩,⟨Z2224,(R Z6566 u128 128),Z2224,Z2224⟩,⟨(R u124 Z3032 124),(R Z7370 u44 44),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z573,Z4957,Z573,Z573⟩,⟨(R u29 Z1502 29),Z5616,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6833,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3335,(R (R Z7465 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,Z7691,(R u1 Z100 1)⟩,⟨Z1122,(R (R Z5239 u39 39) u103 103),Z1122,Z1122⟩,⟨Z1837,Z6018,Z1837,Z1837⟩,⟨Z2744,Z6995,Z2744,Z2744⟩⟩,⟨⟨(R Z298 u78 78),Z3886,(R (R Z7831 u44 44) u128 128),(R Z298 u78 78)⟩,⟨Z1247,(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),Z1247,Z1247⟩,⟨Z2042,(R (R Z6318 u16 16) u80 80),Z2042,Z2042⟩,⟨Z2859,(R Z7237 u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u42 (R u14 Z466 14) 42),Z4839,(R u42 (R u14 Z466 14) 42),(R u42 (R u14 Z466 14) 42)⟩,⟨Z1400,Z5510,Z1400,Z1400⟩,⟨(R u124 Z2278 124),(R (R Z6651 u44 44) u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3092 124),(R (R Z7408 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4981,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1564 29),Z5662,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,Z6860,Z2522,Z2522⟩,⟨Z3395,(R (R Z7484 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3716,(R Z7741 u44 44),Z141⟩,⟨Z1149,Z5268,Z1149,Z1149⟩,⟨Z1860,Z6079,Z1860,Z1860⟩,⟨Z2772,Z7039,Z2772,Z2772⟩⟩,⟨⟨Z340,Z4747,Z340,Z340⟩,⟨(R u93 Z1293 93),(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2072,Z6383,Z2072,Z2072⟩,⟨Z2889,Z7266,Z2889,Z2889⟩⟩,⟨⟨Z516,Z4875,Z516,Z516⟩,⟨(R (R Z1439 u20 20) u60 60),Z5536,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2321 109),Z6760,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7429 u16 16) u80 80),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z771 u80 80),Z5006,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1604,Z5711,Z1604,Z1604⟩,⟨(R u113 Z2555 113),Z6892,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3464,Z7567,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3540,Z7646,Z35⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5197 u20 20) u84 84),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1750,(R (R Z5764 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u113 Z2614 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3793,(R Z7779 u44 44),(R Z192 u84 84)⟩,⟨Z1195,(R (R Z5321 u20 20) u84 84),Z1195,Z1195⟩,⟨Z1936,(R (R Z6175 u16 16) u80 80),Z1936,Z1936⟩,⟨Z2822,(R Z7153 u44 44),Z2822,Z2822⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4793 u20 20) u84 84),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1347,Z5443,Z1347,Z1347⟩,⟨(R (R (R u42 Z2159 42) u44 44) u46 46),Z6486,(R (R (R u42 Z2159 42) u44 44) u46 46),(R (R (R u42 Z2159 42) u44 44) u46 46)⟩,⟨Z2999,(R (R Z7305 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z551,(R (R Z4940 u20 20) u84 84),Z551,Z551⟩,⟨(R u93 Z1485 93),(R (R Z5590 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2424 109),(R Z6811 u44 44),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R (R Z3285 u60 60) u62 62),(R (R (R Z7452 u16 16) u80 80) u128 128),(R (R Z3285 u60 60) u62 62),(R (R Z3285 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R Z7670 u44 44),(R u65 Z67 65)⟩,⟨Z1095,Z5222,Z1095,Z1095⟩,⟨(R Z1815 u97 97),Z5962,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u124 Z2668 124),Z6962,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u14 Z267 14),Z3853,(R Z7814 u128 128),(R u14 Z267 14)⟩,⟨Z1221,(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),Z1221,Z1221⟩,⟨Z1966,Z6258,Z1966,Z1966⟩,⟨Z2847,(R (R (R Z7195 u16 16) u44 44) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R Z404 u80 80),Z4817,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1369,(R (R Z5473 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2232,Z6586,Z2232,Z2232⟩,⟨Z3037,(R Z7379 u44 44),Z3037,Z3037⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4965,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5624,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2490 49),Z6842,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3352,(R (R (R Z7469 u16 16) u44 44) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R Z7698 u44 44),(R u1 Z104 1)⟩,⟨Z1133,Z5247,Z1133,Z1133⟩,⟨Z1848,Z6038,Z1848,Z1848⟩,⟨(R Z2755 u62 62),Z7003,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z303,Z3892,(R Z7845 u128 128),Z303⟩,⟨Z1251,(R (R (R (R Z5374 u20 20) u39 39) u84 84) u103 103),Z1251,Z1251⟩,⟨Z2046,(R (R Z6334 u16 16) u80 80),Z2046,Z2046⟩,⟨Z2867,(R Z7241 u44 44),Z2867,Z2867⟩⟩,⟨⟨(R u42 (R u14 Z477 14) 42),Z4848,(R u42 (R u14 Z477 14) 42),(R u42 (R u14 Z477 14) 42)⟩,⟨Z1407,Z5517,Z1407,Z1407⟩,⟨(R u124 Z2288 124),Z6714,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7413 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4986,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1568 29),(R (R Z5672 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),(R Z6864 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3432,(R (R (R Z7488 u16 16) u80 80) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z163,Z3724,(R Z7748 u44 44),Z163⟩,⟨Z1158,(R (R Z5277 u39 39) u103 103),Z1158,Z1158⟩,⟨Z1864,(R Z6098 u128 128),Z1864,Z1864⟩,⟨Z2776,(R (R Z7069 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R Z349 u103 103),Z4770,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1309,Z5418,Z1309,Z1309⟩,⟨Z2076,Z6402,Z2076,Z2076⟩,⟨Z2916,(R Z7273 u44 44),Z2916,Z2916⟩⟩,⟨⟨Z522,(R (R Z4882 u39 39) u103 103),Z522,Z522⟩,⟨Z1445,(R (R Z5543 u39 39) u103 103),Z1445,Z1445⟩,⟨(R (R u109 Z2328 109) u125 125),Z6771,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3211,(R (R Z7434 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z776,Z5020,Z776,Z776⟩,⟨(R Z1629 u16 16),Z5721,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2575,(R (R Z6902 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3489,(R Z7605 u44 44),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R Z7614 u44 44),(R u1 Z4 1)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z5030 u39 39) u103 103),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1654 u128 128),(R (R Z5731 u39 39) u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2587 49),Z6909,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z172,Z3756,Z7754,Z172⟩,⟨Z1172,(R (R Z5288 u39 39) u103 103),Z1172,Z1172⟩,⟨Z1869,Z6118,Z1869,Z1869⟩,⟨Z2783,(R (R Z7076 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z354,(R (R Z4776 u39 39) u103 103),Z354,Z354⟩,⟨Z1321,Z5425,Z1321,Z1321⟩,⟨(R Z2081 u103 103),Z6426,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u113 Z2934 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z536,Z4924,Z536,Z536⟩,⟨(R u124 Z1455 124),Z5555,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2383 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3237,(R (R Z7439 u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R Z7653 u44 44),(R u1 Z40 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5204 u20 20) u84 84),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1762 u97 97) u106 106),Z5803,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2628,(R (R Z6941 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z3811,(R Z7797 u44 44),(R u65 Z232 65)⟩,⟨Z1200,(R (R Z5329 u20 20) u84 84),Z1200,Z1200⟩,⟨(R Z1948 u46 46),Z6198,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2836 u103 103),Z7178,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z385,Z4801,Z385,Z385⟩,⟨Z1352,Z5453,Z1352,Z1352⟩,⟨(R Z2211 u44 44),Z6534,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3022 u60 60),Z7344,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z561,(R (R Z4946 u20 20) u84 84),Z561,Z561⟩,⟨(R u93 Z1491 93),Z5599,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),(R Z6822 u44 44),(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,⟨Z3320,(R (R Z7457 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z87,Z3618,(R Z7677 u128 128),Z87⟩,⟨Z1111,(R (R Z5227 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1822,Z5986,Z1822,Z1822⟩,⟨(R u113 Z2713 113),(R Z6975 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z286,Z3875,(R (R Z7822 u44 44) u128 128),Z286⟩,⟨Z1231,(R (R Z5354 u20 20) u84 84),Z1231,Z1231⟩,⟨Z1972,(R (R Z6294 u16 16) u80 80),Z1972,Z1972⟩,⟨Z2852,(R (R (R Z7201 u16 16) u80 80) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z440 65),Z4826,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R (R Z5482 u39 39) u103 103),Z1388,Z1388⟩,⟨Z2239,Z6606,Z2239,Z2239⟩,⟨Z3051,(R (R Z7401 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z600,Z4970,Z600,Z600⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5642,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2506 113),Z6848,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3372,(R (R Z7474 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3679,(R (R Z7717 u44 44) u128 128),(R u65 Z125 65)⟩,⟨Z1142,Z5254,Z1142,Z1142⟩,⟨Z1853,Z6054,Z1853,Z1853⟩,⟨(R u126 Z2762 126),Z7014,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z321,Z4738,Z321,Z321⟩,⟨(R u29 Z1260 29),(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2053 u39 39),Z6350,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2876,(R Z7250 u44 44),Z2876,Z2876⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4859,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1412,(R (R Z5524 u39 39) u103 103),Z1412,Z1412⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6752,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7421 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R Z4994 u39 39) u103 103),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1583 93),(R (R Z5683 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2532 49),Z6869,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3454,Z7527,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z7635,(R u65 Z19 65)⟩,⟨(R (R Z930 u81 81) u84 84),Z5043,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5749,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2591 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z180,Z3761,(R Z7769 u44 44),Z180⟩,⟨Z1179,Z5309,Z1179,Z1179⟩,⟨(R u109 Z1905 109),Z6138,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2802,Z7085,Z2802,Z2802⟩⟩,⟨⟨Z360,(R (R Z4785 u20 20) u84 84),Z360,Z360⟩,⟨Z1328,Z5432,Z1328,Z1328⟩,⟨(R u109 Z2121 109),(R Z6446 u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7297 u16 16) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z543,(R (R Z4929 u39 39) u103 103),Z543,Z543⟩,⟨(R u29 Z1472 29),(R (R Z5565 u39 39) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2395 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7444 u16 16) u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3581,Z7661,(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),Z5210,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z5827 u39 39) u103 103),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6946,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z247,Z3823,(R (R Z7802 u44 44) u128 128),Z247⟩,⟨Z1205,(R (R Z5334 u20 20) u84 84),Z1205,Z1205⟩,⟨Z1954,Z6218,Z1954,Z1954⟩,⟨Z2840,(R (R Z7188 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z392,(R (R Z4805 u39 39) u103 103),Z392,Z392⟩,⟨Z1356,Z5458,Z1356,Z1356⟩,⟨Z2219,Z6554,Z2219,Z2219⟩,⟨(R u124 Z3029 124),Z7356,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z565,Z4953,Z565,Z565⟩,⟨(R (R u93 Z1499 93) u125 125),Z5607,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2472,Z6830,Z2472,Z2472⟩,⟨Z3327,(R (R Z7462 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,Z7688,(R u1 Z91 1)⟩,⟨Z1117,Z5235,Z1117,Z1117⟩,⟨Z1830,(R Z6002 u44 44),Z1830,Z1830⟩,⟨(R u113 Z2726 113),Z6983,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3883,(R Z7827 u44 44),(R Z295 u78 78)⟩,⟨Z1241,(R (R Z5362 u20 20) u84 84),Z1241,Z1241⟩,⟨Z1976,(R (R Z6306 u16 16) u80 80),Z1976,Z1976⟩,⟨Z2856,Z7232,Z2856,Z2856⟩⟩,⟨⟨Z455,Z4834,Z455,Z455⟩,⟨Z1394,Z5498,Z1394,Z1394⟩,⟨Z2275,(R Z6630 u44 44),Z2275,Z2275⟩,⟨(R u124 Z3086 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z611,Z4978,Z611,Z611⟩,⟨(R u29 Z1555 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z6855 u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3384,(R (R Z7479 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3708,Z7737,(R u65 Z129 65)⟩,⟨Z1146,Z5262,Z1146,Z1146⟩,⟨Z1857,Z6070,Z1857,Z1857⟩,⟨(R u126 Z2769 126),(R Z7019 u44 44),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z331,Z4742,Z331,Z331⟩,⟨(R u93 Z1286 93),(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2069,Z6366,Z2069,Z2069⟩,⟨Z2885,Z7257,Z2885,Z2885⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R Z4868 u39 39) u103 103),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1419,Z5532,Z1419,Z1419⟩,⟨(R u109 Z2317 109),Z6756,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u126 Z3202 126),(R (R Z7426 u16 16) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5002,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z5704,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3460,(R Z7548 u44 44),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,Z7643,(R u65 Z25 65)⟩,⟨(R Z934 u81 81),(R (R Z5194 u20 20) u84 84),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u42 Z1730 42),Z5760,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2605 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z189,Z3765,(R Z7776 u44 44),Z189⟩,⟨Z1190,(R (R Z5317 u20 20) u84 84),Z1190,Z1190⟩,⟨Z1925,Z6162,Z1925,Z1925⟩,⟨Z2817,(R Z7117 u128 128),Z2817,Z2817⟩⟩,⟨⟨Z369,(R (R Z4789 u20 20) u84 84),Z369,Z369⟩,⟨Z1342,Z5437,Z1342,Z1342⟩,⟨(R u42 Z2156 42),(R Z6466 u44 44),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z7301 u16 16) u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z547,(R (R Z4937 u20 20) u84 84),Z547,Z547⟩,⟨(R u29 Z1477 29),Z5583,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2412 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3273,(R (R Z7448 u16 16) u80 80),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R Z7667 u44 44),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),Z5216,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5915,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2660,Z6954,Z2660,Z2660⟩⟩,⟨⟨Z263,Z3830,(R Z7807 u128 128),Z263⟩,⟨Z1215,(R (R Z5341 u20 20) u84 84),Z1215,Z1215⟩,⟨Z1962,Z6242,Z1962,Z1962⟩,⟨Z2844,(R (R Z7192 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z401 u80 80),Z4814,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1360,(R (R Z5465 u39 39) u103 103),Z1360,Z1360⟩,⟨Z2229,Z6570,Z2229,Z2229⟩,⟨(R u124 Z3033 124),Z7371,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z579,(R (R Z4958 u39 39) u103 103),Z579,Z579⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5617 u39 39) u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6839,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3337,(R (R Z7466 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,Z7693,(R u1 Z101 1)⟩,⟨Z1125,Z5241,Z1125,Z1125⟩,⟨Z1845,(R Z6026 u128 128),Z1845,Z1845⟩,⟨Z2746,Z6996,Z2746,Z2746⟩⟩,⟨⟨(R Z299 u78 78),Z3887,Z7833,(R Z299 u78 78)⟩,⟨(R Z1248 u84 84),(R (R Z5369 u20 20) u84 84),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2043,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2043,Z2043⟩,⟨Z2860,Z7238,Z2860,Z2860⟩⟩,⟨⟨(R u14 Z471 14),Z4840,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1402,Z5511,Z1402,Z1402⟩,⟨(R u124 Z2285 124),Z6658,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3093 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z615,Z4982,Z615,Z615⟩,⟨(R u29 Z1565 29),(R (R Z5664 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),Z6861,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3399,(R (R (R Z7485 u16 16) u80 80) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z146,Z3718,Z7742,Z146⟩,⟨Z1152,(R (R Z5269 u39 39) u103 103),Z1152,Z1152⟩,⟨Z1861,Z6086,Z1861,Z1861⟩,⟨Z2773,(R (R Z7053 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z343,Z4750,Z343,Z343⟩,⟨(R u93 Z1299 93),(R (R Z5404 u20 20) u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2073,Z6386,Z2073,Z2073⟩,⟨(R Z2890 u128 128),Z7267,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z518,(R (R Z4877 u39 39) u103 103),Z518,Z518⟩,⟨Z1440,Z5538,Z1440,Z1440⟩,⟨(R u109 Z2322 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R Z7430 u16 16) u80 80),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z5008,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1606,Z5716,Z1606,Z1606⟩,⟨(R u113 Z2556 113),Z6895,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3465,Z7576,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3545,Z7647,(R u1 Z36 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5198 u20 20) u84 84),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1751,(R (R Z5767 u39 39) u103 103),Z1751,Z1751⟩,⟨(R u113 Z2615 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3794,(R (R Z7781 u44 44) u128 128),(R Z193 u84 84)⟩,⟨Z1196,(R (R Z5323 u20 20) u84 84),Z1196,Z1196⟩,⟨Z1937,Z6178,Z1937,Z1937⟩,⟨Z2828,(R (R Z7157 u44 44) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4795 u20 20) u84 84),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1348,Z5445,Z1348,Z1348⟩,⟨Z2189,Z6494,Z2189,Z2189⟩,⟨Z3011,(R (R (R Z7306 u16 16) u80 80) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z555,(R (R Z4941 u20 20) u84 84),Z555,Z555⟩,⟨(R u93 Z1486 93),Z5592,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,Z6818,Z2435,Z2435⟩,⟨(R (R Z3286 u60 60) u62 62),(R (R Z7453 u16 16) u80 80),(R (R Z3286 u60 60) u62 62),(R (R Z3286 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R (R Z7672 u44 44) u128 128),(R u65 Z68 65)⟩,⟨Z1098,Z5223,Z1098,Z1098⟩,⟨(R (R Z1817 u97 97) u103 103),Z5966,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u124 Z2671 124),Z6966,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z270,Z3854,(R Z7816 u128 128),Z270⟩,⟨(R Z1224 u20 20),(R (R Z5348 u20 20) u84 84),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1967,Z6262,Z1967,Z1967⟩,⟨Z2848,(R (R Z7196 u16 16) u80 80),Z2848,Z2848⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4818 u39 39) u103 103),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1370,Z5475,Z1370,Z1370⟩,⟨Z2235,Z6590,Z2235,Z2235⟩,⟨Z3041,(R (R Z7382 u44 44) u128 128),Z3041,Z3041⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4966,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1527 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2491 49),Z6843,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3353,(R (R (R Z7470 u16 16) u44 44) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,Z7699,(R u65 Z115 65)⟩,⟨Z1134,Z5248,Z1134,Z1134⟩,⟨Z1849,(R (R Z6042 u16 16) u80 80),Z1849,Z1849⟩,⟨Z2757,Z7004,Z2757,Z2757⟩⟩,⟨⟨Z306,Z4734,Z306,Z306⟩,⟨(R Z1252 u84 84),(R (R Z5376 u20 20) u84 84),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2047,(R (R Z6342 u16 16) u80 80),Z2047,Z2047⟩,⟨Z2869,Z7242,Z2869,Z2869⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),Z4850,(R u42 (R u14 Z478 14) 42),(R u42 (R u14 Z478 14) 42)⟩,⟨Z1408,Z5520,Z1408,Z1408⟩,⟨(R Z2290 u106 106),(R (R Z6716 u16 16) u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7414 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4987,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1569 29),Z5674,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2528 49),(R Z6865 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3433,(R Z7505 u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3733,(R Z7749 u44 44),(R Z164 u20 20)⟩,⟨Z1160,Z5279,Z1160,Z1160⟩,⟨Z1865,Z6102,Z1865,Z1865⟩,⟨(R u126 Z2777 126),(R (R Z7070 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z350 u103 103),Z4771,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1310,Z5419,Z1310,Z1310⟩,⟨(R Z2077 u103 103),Z6410,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u113 Z2921 113),(R Z7274 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z524,Z4900,Z524,Z524⟩,⟨(R u124 Z1446 124),Z5547,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2357 109),(R Z6772 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3216,(R (R Z7435 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨Z883,(R (R Z5021 u39 39) u103 103),Z883,Z883⟩,⟨(R Z1630 u16 16),Z5724,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2576 49),Z6903,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3491,Z7607,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R (R Z7617 u44 44) u128 128),(R u1 Z8 1)⟩,⟨Z926,(R (R Z5031 u39 39) u103 103),Z926,Z926⟩,⟨(R (R Z1655 u80 80) u128 128),Z5739,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2588 49),(R Z6910 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z174,Z3758,Z7757,Z174⟩,⟨Z1175,(R (R Z5291 u39 39) u103 103),Z1175,Z1175⟩,⟨Z1870,Z6122,Z1870,Z1870⟩,⟨Z2787,(R (R Z7078 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z356,Z4780,Z356,Z356⟩,⟨Z1322,Z5427,Z1322,Z1322⟩,⟨Z2082,Z6434,Z2082,Z2082⟩,⟨(R Z2942 u125 125),(R (R Z7294 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z539,Z4925,Z539,Z539⟩,⟨(R u124 Z1458 124),Z5558,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2385 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3257,(R (R Z7440 u16 16) u80 80),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,Z7656,(R u1 Z41 1)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5207 u20 20) u84 84),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1763 u97 97) u106 106),Z5806,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R Z2649 u60 60),(R (R Z6942 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3813,(R Z7798 u44 44),(R u65 Z233 65)⟩,⟨Z1201,(R (R Z5330 u20 20) u84 84),Z1201,Z1201⟩,⟨(R Z1950 u46 46),Z6202,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2837 u103 103),Z7179,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z386,Z4802,Z386,Z386⟩,⟨Z1353,Z5454,Z1353,Z1353⟩,⟨(R Z2212 u44 44),Z6538,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3024 u60 60),Z7345,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z562,(R (R Z4948 u20 20) u84 84),Z562,Z562⟩,⟨(R u93 Z1493 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u46 46),Z6823,(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,⟨Z3321,(R (R Z7459 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z7678,Z88⟩,⟨Z1113,Z5229,Z1113,Z1113⟩,⟨Z1824,Z5990,Z1824,Z1824⟩,⟨(R u113 Z2714 113),Z6976,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z289,Z3880,(R Z7823 u44 44),Z289⟩,⟨Z1235,(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),Z1235,Z1235⟩,⟨Z1973,(R (R Z6295 u16 16) u80 80),Z1973,Z1973⟩,⟨Z2853,(R Z7214 u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z441 65),Z4827,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,(R (R Z5484 u39 39) u103 103),Z1389,Z1389⟩,⟨Z2240,Z6614,Z2240,Z2240⟩,⟨(R u124 Z3080 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z601,(R (R Z4971 u39 39) u103 103),Z601,Z601⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5646,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2507 113),(R Z6849 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,(R (R Z7475 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3689,Z7733,(R u65 Z126 65)⟩,⟨Z1143,Z5257,Z1143,Z1143⟩,⟨Z1854,Z6058,Z1854,Z1854⟩,⟨Z2763,(R Z7015 u128 128),Z2763,Z2763⟩⟩,⟨⟨(R Z323 u39 39),Z4739,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1261 29),(R (R Z5384 u20 20) u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2055 u39 39),Z6354,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2878,Z7251,Z2878,Z2878⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R (R Z4860 u39 39) u103 103),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1413,Z5526,Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6753,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4996,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u93 Z1590 93),(R (R Z5686 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),Z6871,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3455,(R Z7532 u44 44),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R Z7636 u44 44),(R u65 Z20 65)⟩,⟨(R (R Z931 u81 81) u84 84),Z5046,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1712,(R (R Z5753 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2602 113),Z6922,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z182,Z3762,Z7770,Z182⟩,⟨Z1180,(R (R Z5313 u20 20) u84 84),Z1180,Z1180⟩,⟨(R u109 Z1906 109),(R Z6142 u44 44),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2805,Z7086,Z2805,Z2805⟩⟩,⟨⟨Z363,(R (R Z4786 u20 20) u84 84),Z363,Z363⟩,⟨Z1330,Z5433,Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z6454,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2976 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z544,Z4931,Z544,Z544⟩,⟨(R u29 Z1473 29),Z5573,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2398 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7445 u16 16) u80 80),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3582,Z7662,(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),Z5211,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1789 u33 33),(R (R Z5834 u39 39) u103 103),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6950,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u14 Z255 14),Z3824,Z7803,(R u14 Z255 14)⟩,⟨Z1209,(R (R Z5336 u20 20) u84 84),Z1209,Z1209⟩,⟨Z1956,(R (R Z6234 u16 16) u80 80),Z1956,Z1956⟩,⟨Z2841,(R (R Z7189 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z395,Z4809,Z395,Z395⟩,⟨Z1357,Z5460,Z1357,Z1357⟩,⟨Z2220,Z6558,Z2220,Z2220⟩,⟨(R u124 Z3030 124),Z7362,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z567,Z4954,Z567,Z567⟩,⟨Z1500,Z5608,Z1500,Z1500⟩,⟨(R Z2482 u128 128),Z6831,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3328,(R (R Z7463 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,Z7689,(R u1 Z92 1)⟩,⟨Z1119,Z5236,Z1119,Z1119⟩,⟨Z1831,Z6006,Z1831,Z1831⟩,⟨(R Z2731 u125 125),(R Z6991 u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z296,Z3884,(R Z7828 u44 44),Z296⟩,⟨Z1242,(R (R Z5363 u20 20) u84 84),Z1242,Z1242⟩,⟨Z2030,(R (R Z6310 u16 16) u80 80),Z2030,Z2030⟩,⟨Z2857,Z7234,Z2857,Z2857⟩⟩,⟨⟨Z459,Z4837,Z459,Z459⟩,⟨Z1395,Z5505,Z1395,Z1395⟩,⟨(R u124 Z2276 124),(R Z6638 u44 44),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3087 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4979,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1556 29),Z5657,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),(R Z6856 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3385,(R (R Z7481 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,Z7739,(R u65 Z130 65)⟩,⟨Z1147,Z5264,Z1147,Z1147⟩,⟨Z1858,(R Z6074 u44 44),Z1858,Z1858⟩,⟨Z2770,(R (R Z7021 u44 44) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z332,(R (R Z4743 u39 39) u103 103),Z332,Z332⟩,⟨(R u93 Z1287 93),(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2070,(R Z6374 u44 44),Z2070,Z2070⟩,⟨(R Z2887 u128 128),(R Z7258 u44 44),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z512,Z4871,Z512,Z512⟩,⟨Z1425,Z5533,Z1425,Z1425⟩,⟨(R u109 Z2318 109),(R Z6757 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u126 Z3203 126),(R (R (R Z7427 u16 16) u44 44) u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5003,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1594 93),Z5708,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),Z6887,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3462,(R (R Z7551 u44 44) u128 128),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3534,Z7644,(R u65 Z28 65)⟩,⟨Z936,(R (R Z5195 u20 20) u84 84),Z936,Z936⟩,⟨Z1731,(R (R Z5762 u39 39) u103 103),Z1731,Z1731⟩,⟨(R u113 Z2612 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3767,(R Z7777 u44 44),(R Z190 u84 84)⟩,⟨Z1192,(R (R Z5318 u20 20) u84 84),Z1192,Z1192⟩,⟨Z1928,Z6170,Z1928,Z1928⟩,⟨Z2818,Z7133,Z2818,Z2818⟩⟩,⟨⟨Z372,(R (R Z4790 u20 20) u84 84),Z372,Z372⟩,⟨Z1343,Z5439,Z1343,Z1343⟩,⟨(R (R (R u42 Z2157 42) u44 44) u46 46),Z6470,(R (R (R u42 Z2157 42) u44 44) u46 46),(R (R (R u42 Z2157 42) u44 44) u46 46)⟩,⟨(R u124 Z2987 124),(R (R Z7302 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z548,(R (R Z4938 u20 20) u84 84),Z548,Z548⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5587,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2420 109),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3274,(R (R Z7449 u16 16) u80 80),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3594,(R Z7668 u44 44),(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),Z5218,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5954,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u124 Z2662 124),Z6959,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u14 Z264 14),Z3841,Z7808,(R u14 Z264 14)⟩,⟨Z1216,(R (R Z5342 u20 20) u84 84),Z1216,Z1216⟩,⟨Z1963,Z6246,Z1963,Z1963⟩,⟨Z2845,(R (R Z7193 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z402,Z4815,Z402,Z402⟩,⟨Z1363,Z5469,Z1363,Z1363⟩,⟨Z2230,(R Z6574 u44 44),Z2230,Z2230⟩,⟨(R u124 Z3034 124),Z7372,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4960,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1505 29),Z5619,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6840,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3339,(R (R (R Z7467 u16 16) u80 80) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,Z7695,(R u1 Z102 1)⟩,⟨Z1128,Z5243,Z1128,Z1128⟩,⟨Z1846,Z6030,Z1846,Z1846⟩,⟨Z2750,Z6997,Z2750,Z2750⟩⟩,⟨⟨Z300,Z3888,(R Z7836 u128 128),Z300⟩,⟨(R Z1249 u84 84),(R (R Z5372 u20 20) u84 84),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2044,(R (R Z6326 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2863,Z7239,Z2863,Z2863⟩⟩,⟨⟨(R u42 (R u14 Z472 14) 42),(R (R Z4841 u39 39) u103 103),(R u42 (R u14 Z472 14) 42),(R u42 (R u14 Z472 14) 42)⟩,⟨Z1403,(R (R Z5513 u39 39) u103 103),Z1403,Z1403⟩,⟨Z2286,Z6666,Z2286,Z2286⟩,⟨(R u124 Z3094 124),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4983 u39 39) u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1566 29),Z5666,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),(R Z6862 u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3422,(R (R Z7486 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z159,Z3719,Z7746,Z159⟩,⟨Z1154,Z5271,Z1154,Z1154⟩,⟨Z1862,Z6090,Z1862,Z1862⟩,⟨(R u126 Z2774 126),Z7054,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z347,(R (R Z4768 u20 20) u84 84),Z347,Z347⟩,⟨(R Z1304 u81 81),(R (R Z5407 u20 20) u84 84),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2074,Z6390,Z2074,Z2074⟩,⟨(R Z2891 u128 128),(R Z7271 u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z519,(R (R Z4878 u39 39) u103 103),Z519,Z519⟩,⟨Z1442,Z5541,Z1442,Z1442⟩,⟨(R u109 Z2324 109),Z6769,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z7432 u16 16) u80 80),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z5011,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1624,(R (R Z5717 u39 39) u103 103),Z1624,Z1624⟩,⟨(R u113 Z2557 113),Z6896,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3467,(R Z7590 u44 44),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3546,Z7648,(R u1 Z37 1)⟩,⟨Z979,(R (R Z5199 u20 20) u84 84),Z979,Z979⟩,⟨(R (R Z1759 u97 97) u106 106),(R (R Z5790 u39 39) u103 103),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u113 Z2616 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3795,Z7782,(R u1 Z195 1)⟩,⟨Z1197,(R (R Z5326 u20 20) u84 84),Z1197,Z1197⟩,⟨Z1940,Z6182,Z1940,Z1940⟩,⟨Z2831,(R (R Z7173 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z380,(R (R Z4798 u20 20) u84 84),Z380,Z380⟩,⟨Z1349,(R (R Z5446 u39 39) u103 103),Z1349,Z1349⟩,⟨Z2205,Z6498,Z2205,Z2205⟩,⟨Z3016,Z7320,Z3016,Z3016⟩⟩,⟨⟨Z557,(R (R Z4942 u20 20) u84 84),Z557,Z557⟩,⟨(R u93 Z1487 93),Z5594,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2443,Z6819,Z2443,Z2443⟩,⟨Z3317,(R (R (R Z7454 u16 16) u44 44) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,Z7673,(R u65 Z69 65)⟩,⟨Z1102,Z5224,Z1102,Z1102⟩,⟨Z1818,(R (R Z5970 u16 16) u80 80),Z1818,Z1818⟩,⟨(R Z2677 u84 84),Z6971,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z276,Z3861,(R Z7817 u128 128),Z276⟩,⟨(R Z1226 u20 20),(R (R Z5351 u20 20) u84 84),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1968,(R Z6266 u44 44),Z1968,Z1968⟩,⟨Z2849,(R (R Z7197 u16 16) u80 80),Z2849,Z2849⟩⟩,⟨⟨Z406,Z4820,Z406,Z406⟩,⟨Z1380,Z5476,Z1380,Z1380⟩,⟨Z2236,Z6594,Z2236,Z2236⟩,⟨Z3042,Z7383,Z3042,Z3042⟩⟩,⟨⟨Z593,Z4967,Z593,Z593⟩,⟨(R u93 Z1528 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2496 49),Z6845,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3355,(R (R (R Z7471 u16 16) u44 44) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3671,Z7706,(R u65 Z116 65)⟩,⟨Z1137,Z5249,Z1137,Z1137⟩,⟨Z1850,(R (R Z6043 u16 16) u80 80),Z1850,Z1850⟩,⟨(R Z2758 u62 62),(R Z7009 u44 44),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z308,(R (R Z4735 u20 20) u84 84),Z308,Z308⟩,⟨(R Z1253 u84 84),(R (R Z5377 u20 20) u84 84),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2048,(R (R Z6343 u16 16) u80 80),Z2048,Z2048⟩,⟨Z2870,(R Z7247 u128 128),Z2870,Z2870⟩⟩,⟨⟨Z488,(R (R Z4851 u39 39) u103 103),Z488,Z488⟩,⟨Z1409,Z5521,Z1409,Z1409⟩,⟨(R u45 Z2302 45),(R Z6724 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7415 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4990,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),Z5676,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),(R Z6866 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3434,Z7522,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3735,(R Z7750 u44 44),(R Z165 u20 20)⟩,⟨Z1165,Z5281,Z1165,Z1165⟩,⟨Z1866,Z6106,Z1866,Z1866⟩,⟨(R u126 Z2778 126),(R (R Z7073 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z351 u103 103),Z4772,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1315,Z5420,Z1315,Z1315⟩,⟨(R Z2078 u103 103),Z6414,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u113 Z2927 113),(R Z7276 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z525,(R (R Z4921 u20 20) u84 84),Z525,Z525⟩,⟨(R u124 Z1449 124),Z5550,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6773,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3232,(R (R Z7436 u16 16) u80 80),Z3232,Z3232⟩⟩,⟨⟨Z900,Z5023,Z900,Z900⟩,⟨(R Z1631 u16 16),(R (R Z5726 u39 39) u103 103),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2577 49),Z6905,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3493,(R Z7611 u128 128),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3501,Z7618,(R u1 Z12 1)⟩,⟨Z927,(R (R Z5032 u39 39) u103 103),Z927,Z927⟩,⟨(R (R Z1656 u80 80) u128 128),Z5742,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2589 49),Z6911,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z176,Z3759,(R Z7758 u128 128),Z176⟩,⟨Z1177,Z5299,Z1177,Z1177⟩,⟨Z1871,Z6130,Z1871,Z1871⟩,⟨Z2789,(R (R Z7080 u16 16) u80 80),Z2789,Z2789⟩⟩,⟨⟨Z357,Z4783,Z357,Z357⟩,⟨Z1323,Z5430,Z1323,Z1323⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6438,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2946,(R (R Z7295 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z541,Z4926,Z541,Z541⟩,⟨(R Z1460 u84 84),(R (R Z5560 u39 39) u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2386 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7442 u16 16) u80 80),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,(R Z7659 u128 128),(R u1 Z42 1)⟩,⟨(R (R Z986 u81 81) u84 84),Z5208,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1765,Z5813,Z1765,Z1765⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6944 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3818,(R Z7799 u44 44),(R u65 Z239 65)⟩,⟨Z1203,(R (R Z5331 u20 20) u84 84),Z1203,Z1203⟩,⟨Z1951,(R Z6206 u44 44),Z1951,Z1951⟩,⟨(R Z2838 u103 103),Z7180,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z389,Z4803,Z389,Z389⟩,⟨Z1354,Z5455,Z1354,Z1354⟩,⟨Z2217,(R Z6542 u44 44),Z2217,Z2217⟩,⟨(R u124 Z3026 124),Z7353,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z563,(R (R Z4951 u20 20) u84 84),Z563,Z563⟩,⟨(R u93 Z1494 93),Z5602,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u46 46),Z6825,(R (R (R Z2461 u16 16) u44 44) u46 46),(R (R (R Z2461 u16 16) u44 44) u46 46)⟩,⟨Z3323,(R (R (R Z7460 u16 16) u80 80) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R Z7681 u128 128),(R u1 Z89 1)⟩,⟨Z1114,Z5231,Z1114,Z1114⟩,⟨Z1825,Z5994,Z1825,Z1825⟩,⟨(R u113 Z2719 113),Z6977,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,Z3881,(R Z7824 u44 44),Z292⟩,⟨Z1236,(R (R Z5357 u20 20) u84 84),Z1236,Z1236⟩,⟨Z1974,(R (R Z6298 u16 16) u80 80),Z1974,Z1974⟩,⟨Z2854,Z7228,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z446 65),Z4829,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1391,(R (R Z5487 u39 39) u103 103),Z1391,Z1391⟩,⟨Z2241,Z6622,Z2241,Z2241⟩,⟨(R u124 Z3081 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z605,Z4973,Z605,Z605⟩,⟨Z1553,Z5649,Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z6850,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,(R (R Z7477 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,(R Z7734 u44 44),(R u65 Z127 65)⟩,⟨Z1144,Z5259,Z1144,Z1144⟩,⟨Z1855,Z6062,Z1855,Z1855⟩,⟨Z2764,(R Z7016 u44 44),Z2764,Z2764⟩⟩,⟨⟨Z328,Z4740,Z328,Z328⟩,⟨(R Z1278 u17 17),(R (R Z5386 u20 20) u84 84),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2067,Z6358,Z2067,Z2067⟩,⟨Z2879,Z7253,Z2879,Z2879⟩⟩,⟨⟨(R Z509 u106 106),Z4864,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1414,Z5528,Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z6754,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7424 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z724,Z4998,Z724,Z724⟩,⟨(R u93 Z1591 93),Z5694,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),Z6872,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3456,Z7533,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,Z7637,(R u65 Z21 65)⟩,⟨(R (R Z932 u81 81) u84 84),Z5053,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u42 Z1723 42),Z5755,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2603 113),Z6923,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z185,Z3763,Z7774,Z185⟩,⟨Z1181,(R (R Z5314 u20 20) u84 84),Z1181,Z1181⟩,⟨(R (R Z1920 u97 97) u103 103),Z6146,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R Z2810 u39 39),Z7089,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z365,(R (R Z4787 u20 20) u84 84),Z365,Z365⟩,⟨Z1335,Z5434,Z1335,Z1335⟩,⟨(R u109 Z2128 109),Z6458,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u126 Z2979 126),(R (R Z7299 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z545,Z4933,Z545,Z545⟩,⟨(R u29 Z1474 29),Z5576,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2409 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3263 u125 125),(R (R (R Z7446 u16 16) u44 44) u80 80),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3585,Z7663,(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),Z5213,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1799,Z5859,Z1799,Z1799⟩,⟨(R (R Z2654 u20 20) u60 60),Z6951,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u14 Z261 14),Z3826,Z7804,(R u14 Z261 14)⟩,⟨Z1210,(R (R Z5339 u20 20) u84 84),Z1210,Z1210⟩,⟨Z1957,(R (R Z6235 u16 16) u80 80),Z1957,Z1957⟩,⟨Z2842,(R (R Z7190 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z398,Z4812,Z398,Z398⟩,⟨Z1358,Z5463,Z1358,Z1358⟩,⟨Z2223,Z6562,Z2223,Z2223⟩,⟨(R u124 Z3031 124),Z7364,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z568,Z4955,Z568,Z568⟩,⟨(R u29 Z1501 29),(R (R Z5609 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2483 u80 80),(R Z6832 u44 44),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3333,(R (R Z7464 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3639,(R Z7690 u44 44),(R u1 Z99 1)⟩,⟨Z1120,Z5238,Z1120,Z1120⟩,⟨Z1834,Z6014,Z1834,Z1834⟩,⟨Z2734,(R Z6994 u44 44),Z2734,Z2734⟩⟩,⟨⟨(R Z297 u78 78),Z3885,(R (R Z7829 u44 44) u128 128),(R Z297 u78 78)⟩,⟨Z1243,(R (R Z5364 u20 20) u84 84),Z1243,Z1243⟩,⟨Z2041,(R (R Z6314 u16 16) u80 80),Z2041,Z2041⟩,⟨Z2858,Z7236,Z2858,Z2858⟩⟩,⟨⟨(R u14 Z465 14),Z4838,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1396,Z5509,Z1396,Z1396⟩,⟨Z2277,(R Z6642 u44 44),Z2277,Z2277⟩,⟨(R u124 Z3088 124),(R (R Z7407 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4980,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1557 29),Z5659,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6857,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3393,(R (R (R Z7482 u16 16) u80 80) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z139,Z3715,(R Z7740 u128 128),Z139⟩,⟨Z1148,Z5267,Z1148,Z1148⟩,⟨Z1859,Z6078,Z1859,Z1859⟩,⟨(R u126 Z2771 126),Z7022,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z334,Z4745,Z334,Z334⟩,⟨(R u93 Z1292 93),(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2071,Z6378,Z2071,Z2071⟩,⟨(R Z2888 u128 128),Z7259,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z513,Z4872,Z513,Z513⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5534 u39 39) u103 103),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2319 109),Z6758,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7428 u16 16) u80 80),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨Z767,(R (R Z5004 u39 39) u103 103),Z767,Z767⟩,⟨(R u93 Z1595 93),(R (R Z5709 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2554 113),Z6891,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3463,Z7552,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3536,(R Z7645 u44 44),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5196 u20 20) u84 84),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1735 u33 33),(R (R Z5763 u39 39) u103 103),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2613 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3773,(R Z7778 u44 44),(R Z191 u84 84)⟩,⟨Z1193,(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),Z1193,Z1193⟩,⟨Z1931,(R (R Z6174 u16 16) u80 80),Z1931,Z1931⟩,⟨Z2820,(R Z7145 u44 44),Z2820,Z2820⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R (R Z4791 u20 20) u39 39) u84 84) u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1344,Z5442,Z1344,Z1344⟩,⟨(R (R (R u42 Z2158 42) u44 44) u46 46),Z6478,(R (R (R u42 Z2158 42) u44 44) u46 46),(R (R (R u42 Z2158 42) u44 44) u46 46)⟩,⟨(R u126 Z2990 126),(R (R Z7303 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z550,(R (R Z4939 u20 20) u84 84),Z550,Z550⟩,⟨(R u93 Z1484 93),Z5589,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),(R Z6799 u44 44),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3284,(R (R Z7451 u16 16) u80 80),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R Z7669 u44 44),(R u65 Z66 65)⟩,⟨(R Z1091 u81 81),Z5221,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5958,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u124 Z2665 124),Z6961,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u14 Z265 14),Z3847,(R Z7811 u128 128),(R u14 Z265 14)⟩,⟨Z1217,(R (R Z5343 u20 20) u84 84),Z1217,Z1217⟩,⟨Z1965,Z6254,Z1965,Z1965⟩,⟨Z2846,(R (R Z7194 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z403 u80 80),Z4816,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1368,Z5472,Z1368,Z1368⟩,⟨Z2231,Z6578,Z2231,Z2231⟩,⟨(R u124 Z3035 124),(R Z7378 u44 44),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4962,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5621,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6841 u44 44),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3351,(R (R (R Z7468 u16 16) u44 44) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3645,Z7697,(R u1 Z103 1)⟩,⟨Z1132,Z5246,Z1132,Z1132⟩,⟨Z1847,Z6034,Z1847,Z1847⟩,⟨Z2753,(R Z7002 u44 44),Z2753,Z2753⟩⟩,⟨⟨Z302,Z3889,(R Z7839 u128 128),Z302⟩,⟨(R Z1250 u84 84),(R (R Z5373 u20 20) u84 84),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2045,(R (R Z6330 u16 16) u80 80),Z2045,Z2045⟩,⟨Z2864,Z7240,Z2864,Z2864⟩⟩,⟨⟨(R u42 Z475 42),Z4845,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1406,Z5515,Z1406,Z1406⟩,⟨(R u124 Z2287 124),Z6694,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3098 124),(R (R Z7411 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4985,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1567 29),Z5671,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R Z6863 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3427,(R (R (R Z7487 u16 16) u80 80) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3722,(R Z7747 u128 128),(R Z162 u20 20)⟩,⟨Z1155,Z5276,Z1155,Z1155⟩,⟨Z1863,Z6094,Z1863,Z1863⟩,⟨(R u126 Z2775 126),(R (R Z7068 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z348 u103 103),Z4769,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1307,(R (R Z5414 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2075,Z6394,Z2075,Z2075⟩,⟨(R Z2892 u128 128),(R Z7272 u44 44),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z521,(R (R Z4879 u39 39) u103 103),Z521,Z521⟩,⟨(R u124 Z1443 124),Z5542,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2326 109),Z6770,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5013 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1627 u16 16),Z5719,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2558 113),Z6901,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3488,Z7593,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3547,(R Z7651 u128 128),(R u1 Z38 1)⟩,⟨Z980,(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),Z980,Z980⟩,⟨(R (R Z1760 u97 97) u106 106),(R (R Z5792 u39 39) u103 103),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u113 Z2617 113),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R Z7786 u128 128),(R u65 Z221 65)⟩,⟨Z1198,(R (R Z5327 u20 20) u84 84),Z1198,Z1198⟩,⟨Z1943,Z6186,Z1943,Z1943⟩,⟨(R Z2834 u103 103),Z7174,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z382,Z4799,Z382,Z382⟩,⟨Z1350,Z5448,Z1350,Z1350⟩,⟨Z2209,(R Z6506 u44 44),Z2209,Z2209⟩,⟨Z3018,Z7332,Z3018,Z3018⟩⟩,⟨⟨Z559,(R (R Z4943 u20 20) u84 84),Z559,Z559⟩,⟨(R u93 Z1489 93),Z5597,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2456 u44 44) u46 46),Z6820,(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,⟨Z3318,(R (R Z7455 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,Z7674,(R u65 Z70 65)⟩,⟨Z1107,Z5225,Z1107,Z1107⟩,⟨Z1819,Z5974,Z1819,Z1819⟩,⟨(R u49 Z2682 49),Z6972,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z277,Z3866,(R Z7818 u44 44),Z277⟩,⟨Z1229,(R (R Z5352 u20 20) u84 84),Z1229,Z1229⟩,⟨Z1969,Z6270,Z1969,Z1969⟩,⟨Z2850,(R (R Z7198 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z408 1),Z4822,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1381,Z5477,Z1381,Z1381⟩,⟨Z2237,(R Z6598 u128 128),Z2237,Z2237⟩,⟨Z3044,(R (R Z7399 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z595,Z4968,Z595,Z595⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5628 u39 39) u103 103),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2499 49),Z6846,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3357,(R (R (R Z7472 u16 16) u44 44) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R Z7713 u44 44),(R u65 Z117 65)⟩,⟨Z1139,(R (R Z5250 u39 39) u103 103),Z1139,Z1139⟩,⟨Z1851,Z6046,Z1851,Z1851⟩,⟨(R Z2759 u62 62),Z7010,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z314,Z4736,Z314,Z314⟩,⟨Z1254,(R (R Z5378 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2049,(R (R (R Z6346 u16 16) u80 80) u128 128),Z2049,Z2049⟩,⟨Z2872,Z7248,Z2872,Z2872⟩⟩,⟨⟨Z499,Z4855,Z499,Z499⟩,⟨Z1410,Z5522,Z1410,Z1410⟩,⟨(R u45 Z2303 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3102 124),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4991,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1581 93),Z5679,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),(R Z6867 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3451,(R Z7524 u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3737,(R Z7751 u44 44),(R Z166 u20 20)⟩,⟨Z1167,Z5284,Z1167,Z1167⟩,⟨Z1867,(R (R Z6110 u16 16) u80 80),Z1867,Z1867⟩,⟨Z2779,(R (R Z7074 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z352 u103 103),Z4773,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1316,Z5422,Z1316,Z1316⟩,⟨(R Z2079 u103 103),Z6418,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u113 Z2928 113),(R (R Z7277 u44 44) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z530,Z4922,Z530,Z530⟩,⟨Z1451,(R (R Z5551 u39 39) u103 103),Z1451,Z1451⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6781 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3234,(R (R (R Z7437 u16 16) u44 44) u80 80),Z3234,Z3234⟩⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z5025,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1632 u16 16),(R (R Z5727 u39 39) u103 103),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2578 49),Z6906,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3495,(R Z7612 u44 44),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41712 ok41712)
