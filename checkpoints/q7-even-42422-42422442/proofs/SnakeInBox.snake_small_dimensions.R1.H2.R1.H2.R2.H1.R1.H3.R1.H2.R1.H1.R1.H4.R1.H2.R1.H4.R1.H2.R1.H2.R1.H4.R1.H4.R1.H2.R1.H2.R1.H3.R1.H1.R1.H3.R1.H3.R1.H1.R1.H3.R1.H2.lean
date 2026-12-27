import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s35066 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408145) (lf 7969885230639977381902) (lf 57349)) (node (lf 1400875) (lf 117660831105102) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 131952938975276) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 1107970730014720014) (lf 1990891) (lf 1990891))) (node (node (lf 9195012228) (lf 3424597) (lf 8707908120375079010326) (lf 9195012228)) (node (lf 62126769446957) (lf 9298023790048298139676) (lf 62126769446957) (lf 62126769446957)) (node (lf 15772262603) (lf 139650057355316) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 972868789379727398) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 954862087519248530) (lf 864776894858919964) (lf 8707908129171172032550) (lf 954862087519248530)) (node (lf 135802102669491) (lf 7896125284738862252062) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 8265105225299742343240) (lf 134704470204565) (lf 134704470204565)) (node (lf 1080995317913796782) (lf 1130533263338471512) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 15101075613) (lf 1135001675037114412) (lf 15101075613) (lf 15101075613)) (node (lf 8389107741) (lf 1008916274136809512) (lf 8389107741) (lf 8389107741)) (node (lf 1826971) (lf 139652339056726) (lf 1826971) (lf 1826971)) (node (lf 13798700558169410289718) (lf 9002803816279254106120) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1335435) (lf 3490079) (lf 8560027921910960783380) (lf 1335435)) (node (lf 11068532865974057410602) (lf 1144030862041055299) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 98531217821732469624815622) (lf 7896107279136445759534) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 1130534358286712852) (lf 15906709733) (lf 15906709733))) (node (node (lf 13758734469) (lf 3195235) (lf 8707655926492527198244) (lf 13758734469)) (node (lf 12282405043) (lf 8265105201110486532124) (lf 12282405043) (lf 12282405043)) (node (lf 5302181903) (lf 1080963973643878454) (lf 5302181903) (lf 5302181903)) (node (lf 68727060930605) (lf 891809493645049904) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 963857191810515078) (lf 864780749256523806) (lf 8560262124484747264048) (lf 963857191810515078)) (node (lf 9076653868811560468630) (lf 139648580960286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 117661435084876) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175194349) (lf 1130538762775740532) (lf 16175194349) (lf 16175194349))) (node (node (lf 29140078370853) (lf 954862087988478004) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309039) (lf 1080980466318344232) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 698140414741495816) (lf 15101305045) (lf 15101305045)) (node (lf 1040507) (lf 8707836055084459556872) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1351813) (lf 3506479) (lf 8707908119275567382548) (lf 1351813)) (node (lf 61026049810471) (lf 1144046257687216240) (lf 61026049810471) (lf 61026049810471)) (node (lf 5973286983) (lf 9371909855430677545006) (lf 5973286983) (lf 5973286983)) (node (lf 7986864231) (lf 1130533258909286422) (lf 7986864231) (lf 7986864231))) (node (node (lf 783713206178758790) (lf 3178869) (lf 8781532974780047196196) (lf 783713206178758790)) (node (lf 134702591025331) (lf 1008893184392364062) (lf 134702591025331) (lf 134702591025331)) (node (lf 925793) (lf 9298077853035035983936) (lf 925793) (lf 925793)) (node (lf 139104396091597) (lf 1130522266074546232) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1261056277933637652) (lf 1144003926154002462) (lf 8560262128882793775160) (lf 1261056277933637652)) (node (lf 12886417590) (lf 95662746484776) (lf 12886417590) (lf 12886417590)) (node (lf 1777753) (lf 1008923970718318670) (lf 1777753) (lf 1777753)) (node (lf 16577880275) (lf 6124994647185017716744) (lf 16577880275) (lf 16577880275))) (node (node (lf 88859811120685952352403462) (lf 918839882200670272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9371810785588483047582) (lf 7084333445201925619756) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8523604047) (lf 1044920334828765192) (lf 8523604047) (lf 8523604047)) (node (lf 14093884496544902398014) (lf 7305586271203111387150) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 7305703369191469744150) (lf 9597689991)) (node (lf 7010555477762724118670) (lf 1134992876326158364) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119310502125765) (lf 109963242962996) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870068535266164902) (lf 1044925283906158628) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 8560081975002093977638) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 9371729702649489375262) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610133) (lf 138551351017536) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438324271) (lf 1130534361507938372) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1548445) (lf 1335336) (lf 9076861041537218084932) (lf 1548445)) (node (lf 1466539) (lf 1008906378532012072) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 9371909876321398472788) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 9002749773083725561864) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 57727649128487) (lf 13422362691) (lf 57727649128487) (lf 57727649128487)) (node (lf 1581233) (lf 8855355984270085161004) (lf 1581233) (lf 1581233)) (node (lf 843877) (lf 792718756098211854) (lf 843877) (lf 843877)) (node (lf 16175079617) (lf 7969741115451901263886) (lf 16175079617) (lf 16175079617))))) (node (node (node (node (lf 548883) (lf 3408153) (lf 9076861011850404134926) (lf 548883)) (node (lf 11611234443) (lf 639011) (lf 11611234443) (lf 11611234443)) (node (lf 125908377247941) (lf 8264952088618760306734) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 747682760227078164) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13422895236) (lf 3490135) (lf 6789149506826970382372) (lf 13422895236)) (node (lf 7583703081) (lf 8265060165114212745244) (lf 7583703081) (lf 7583703081)) (node (lf 1679437) (lf 900819986267308086) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 1062940781927301158) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691241495) (lf 963856087936163868) (lf 7231952435987167510576) (lf 3691241495)) (node (lf 135802102669479) (lf 1008893184392675358) (lf 135802102669479) (lf 135802102669479)) (node (lf 9002984002601856041108) (lf 9371954905720602493000) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1974385) (lf 1062977065811017832) (lf 1974385) (lf 1974385))) (node (node (lf 15033958558) (lf 918829992434565166) (lf 15033958558) (lf 15033958558)) (node (lf 12685058221) (lf 1144024264971190312) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 138553498501216) (lf 2056395) (lf 2056395)) (node (lf 140204310323415) (lf 8560117987306438590472) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1089541) (lf 3326245) (lf 8781442893991406600212) (lf 1089541)) (node (lf 130303739125925) (lf 14362001475) (lf 130303739125925) (lf 130303739125925)) (node (lf 127007083520135) (lf 8855355985369596788782) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443613413) (lf 747682760361295894) (lf 16443613413) (lf 16443613413))) (node (node (lf 112161729888388) (lf 3178857) (lf 7231952429390097743908) (lf 112161729888388)) (node (lf 16308953267) (lf 8855446047466539712540) (lf 16308953267) (lf 16308953267)) (node (lf 7583948877) (lf 9371909859828724056118) (lf 7583948877) (lf 7583948877)) (node (lf 110016824881924623630630988) (lf 1044931880975925296) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7896026205551422750854) (lf 86866653634590) (lf 8781713125362212110384) (lf 7896026205551422750854)) (node (lf 3825655861) (lf 864785690750451752) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 9298167931624653324364) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175194289) (lf 6789041405042750504968) (lf 16175194289) (lf 16175194289))) (node (node (lf 125906229502117) (lf 12080930868) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 14362001448) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 747682759421771784) (lf 14832804045) (lf 14832804045)) (node (lf 2056427) (lf 8707908112678497615880) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 6789140491931134230550) (lf 13221798021)) (node (lf 91277957943850287122137102) (lf 17046683715) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933166964745) (lf 9371954891426951331886) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 1130538756467507222) (lf 7986798631) (lf 7986798631))) (node (node (lf 95668115988614) (lf 3309941) (lf 8781541981979301953572) (lf 95668115988614)) (node (lf 103916265447589) (lf 7084324430306089467934) (lf 103916265447589) (lf 103916265447589)) (node (lf 7718232147) (lf 1080969471202017344) (lf 7718232147) (lf 7718232147)) (node (lf 139104127590573) (lf 1130534360702631992) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 253979) (lf 109955995164712) (lf 8781695115361749106744) (lf 253979)) (node (lf 516147) (lf 11677319208) (lf 516147) (lf 516147)) (node (lf 5973401673) (lf 1080987063388209230) (lf 5973401673) (lf 5973401673)) (node (lf 2007157) (lf 7969669054559328321544) (lf 2007157) (lf 2007157))) (node (node (lf 127005875298439) (lf 963875879145463872) (lf 127005875298439) (lf 127005875298439)) (node (lf 1441187619047702584) (lf 8264952087519248678956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114603743) (lf 1071941932593037320) (lf 17114603743) (lf 17114603743)) (node (lf 17114783967) (lf 6493992582353198022670) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 7231952421693516349462) (lf 10134610055)) (node (lf 8781505959783715618958) (lf 7895990175650529263644) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119310502125705) (lf 1008905279020580916) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 1071946881670430756) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5704687637) (lf 3408255) (lf 7305739406784581795878) (lf 5704687637)) (node (lf 65424767508503) (lf 7896026205547059920926) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726246480931749908) (lf 7822338331533634011208) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 110621361578709332567834702) (lf 1130522267014070342) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10551816850382935736334) (lf 783720904101576748) (lf 9076843028238220197958) (lf 10551816850382935736334)) (node (lf 2056363) (lf 918839882200645672) (lf 2056363) (lf 2056363)) (node (lf 778323) (lf 131955623329876) (lf 778323) (lf 778323)) (node (lf 1135041812513980596) (lf 7969741112153366380552) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31339370061861) (lf 112163272900684) (lf 31339370061861) (lf 31339370061861)) (node (lf 680003) (lf 11543363628) (lf 680003) (lf 680003)) (node (lf 876611) (lf 1130511268139532302) (lf 876611) (lf 876611)) (node (lf 1144052859925168320) (lf 7969786151448175050766) (lf 1144052859925168320) (lf 1144052859925168320))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 7969669061156398088212) (lf 1204357)) (node (lf 15771984011) (lf 138549404860494) (lf 15771984011) (lf 15771984011)) (node (lf 8412634141899923931268) (lf 8264961095818015064110) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 828747553519894548) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3318163) (lf 8560036937906308562980) (lf 11476787339)) (node (lf 132504104607919) (lf 10469621788) (lf 132504104607919) (lf 132504104607919)) (node (lf 13758980293) (lf 9371846809433940754486) (lf 13758980293) (lf 13758980293)) (node (lf 16040943819) (lf 1130537658029604902) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985488019) (lf 10469531676) (lf 8707691961886615994416) (lf 100615985488019)) (node (lf 135801968418967) (lf 8855401012569777553438) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 9372081006510169096264) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584211049) (lf 1130538761970434152) (lf 7584211049) (lf 7584211049))) (node (node (lf 319523) (lf 1080959579020197934) (lf 319523) (lf 319523)) (node (lf 16980091053) (lf 1080976068271767592) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 139654083887216) (lf 6510321749) (lf 6510321749)) (node (lf 1144050111280365782) (lf 9076626821371245559816) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 8560117993903508357140) (lf 2483200005)) (node (lf 12685025453) (lf 15033983072) (lf 12685025453) (lf 12685025453)) (node (lf 1035937878814244998) (lf 1008901980485697582) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 1130504671606538262) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3195245) (lf 8707691955289546227748) (lf 1171471)) (node (lf 31339638464533) (lf 131951865233436) (lf 31339638464533) (lf 31339638464533)) (node (lf 794703) (lf 9371954895824997842998) (lf 794703) (lf 794703)) (node (lf 132507057873101) (lf 1071953478740197424) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3825393673) (lf 1008913529518686238) (lf 8560172056890246201400) (lf 3825393673)) (node (lf 35737953542185) (lf 963864884028997672) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804653068487) (lf 9372026965513663807564) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175145137) (lf 5534689829625983565832) (lf 16175145137) (lf 16175145137))) (node (node (lf 1026915284114751620) (lf 100066497511478) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575583) (lf 1135030259721961512) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 828747552714588168) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050675216444) (lf 8781713103371979554824) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 8560027923010472411158) (lf 2617319431)) (node (lf 97318524477583) (lf 810733698323644444) (lf 97318524477583) (lf 97318524477583)) (node (lf 4899512329) (lf 7896026217641687826484) (lf 4899512329) (lf 4899512329)) (node (lf 15638257863) (lf 1130500274499485732) (lf 15638257863) (lf 15638257863))) (node (node (lf 401417) (lf 3449251) (lf 9076770951952484466724) (lf 401417)) (node (lf 134702591025317) (lf 7084333437505344225310) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 116561118134336) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368016167084) (lf 1130512371275055172) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1269899) (lf 112163272884264) (lf 9076861034940148318264) (lf 1269899)) (node (lf 1548467) (lf 98961281417256) (lf 1548467) (lf 1548467)) (node (lf 123709622509781) (lf 16107044942) (lf 123709622509781) (lf 123709622509781)) (node (lf 68727329169461) (lf 6125057697579801018376) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1035927981061849222) (lf 1080969471201927232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575609) (lf 9298023798844391161900) (lf 12953575609) (lf 12953575609)) (node (lf 17114587295) (lf 1107970729612066824) (lf 17114587295) (lf 17114587295)) (node (lf 17114833121) (lf 7969732108252646506510) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 8707691947592964833302) (lf 13355901063)) (node (lf 35737416622125) (lf 8264952078723155656732) (lf 35737416622125) (lf 35737416622125)) (node (lf 128106595131529) (lf 116560312827956) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282128667113555558440) (lf 792724804284579878) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108525670547) (lf 3539327) (lf 8781478932684030279718) (lf 117108525670547)) (node (lf 65424633159703) (lf 7527136360068471586846) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 963880277192065096) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192090799) (lf 1130533262130511942) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12819095703) (lf 918828892922937388) (lf 9076843038133824847960) (lf 12819095703)) (node (lf 4362575917) (lf 1080969471201902632) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 139652204838996) (lf 1827037) (lf 1827037)) (node (lf 1135041811574325428) (lf 9002758780282980319240) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 57728185999397) (lf 1080976068271767619) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728707) (lf 9298113870836938735660) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1130522263255973902) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 7231952417295469838350) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 6789140490831622602772) (lf 1204359)) (node (lf 59926672416805) (lf 963886881576763476) (lf 59926672416805) (lf 59926672416805)) (node (lf 47834058006599) (lf 105564793733166) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 1130512368053829652) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758603403) (lf 3490145) (lf 7231916400593078714404) (lf 13758603403)) (node (lf 131954281685166) (lf 8855392004271011168284) (lf 131954281685166) (lf 131954281685166)) (node (lf 15906480325) (lf 8855355989767643299894) (lf 15906480325) (lf 15906480325)) (node (lf 1941613) (lf 828759096714264624) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532423) (lf 89620801191966) (lf 7969876242132420296752) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 9298167906335885885470) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 13690847308) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129722695729) (lf 1108015261108060268) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1368227) (lf 1144009973803499566) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 123151745400872) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 698136016694919176) (lf 6241820701) (lf 6241820701)) (node (lf 1144050110474928310) (lf 8707745983091911983112) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 7969876226739257507860) (lf 10000343173)) (node (lf 1433647) (lf 16107044899) (lf 1433647) (lf 1433647)) (node (lf 4899528773) (lf 116559910174766) (lf 4899528773) (lf 4899528773)) (node (lf 7449944167) (lf 1130512368188047382) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301985295) (lf 3244399) (lf 7305793448880598712356) (lf 5301985295)) (node (lf 93089501971846011145191444) (lf 783713199668396062) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 794701) (lf 8265042170506912530496) (lf 794701) (lf 794701)) (node (lf 130307900154029) (lf 1130538758212337712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5972860937) (lf 10940039198) (lf 8560181064089500958776) (lf 5972860937)) (node (lf 106115288719541) (lf 810743593928343592) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571222) (lf 1080980466318344270) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986896947) (lf 8707529810309797806088) (lf 7986896947) (lf 7986896947))) (node (node (lf 30239724199943) (lf 12214362166) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114325175) (lf 1144046255204073512) (lf 17114325175) (lf 17114325175)) (node (lf 8523620447) (lf 891797947497889800) (lf 8523620447) (lf 8523620447)) (node (lf 9335178535360133824700) (lf 9002677718788222386190) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 6494001593950499291158) (lf 4764852231)) (node (lf 131403384971431) (lf 963856087935942684) (lf 131403384971431) (lf 131403384971431)) (node (lf 7047159881) (lf 8265006135112823734324) (lf 7047159881) (lf 7047159881)) (node (lf 16040911015) (lf 891802896575283236) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161191059) (lf 3391869) (lf 9076861023945032040484) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 8264925058224903012382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 9298167925027583557696) (lf 1744981) (lf 1744981)) (node (lf 69826572574799) (lf 1130531062973005892) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1279072875734867994) (lf 116561319460904) (lf 8560181070686570725444) (lf 1279072875734867994)) (node (lf 1564851) (lf 12080021544) (lf 1564851) (lf 1564851)) (node (lf 123159866687700) (lf 17046683726) (lf 123159866687700) (lf 123159866687700)) (node (lf 139104664576213) (lf 7969732104954111623176) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 22542605918217) (lf 1135012667535679552) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581245) (lf 7822320301741961707564) (lf 1581245) (lf 1581245)) (node (lf 1843423) (lf 738675560569667598) (lf 1843423) (lf 1843423)) (node (lf 17114603713) (lf 9002749776382260445198) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 335881) (lf 3342663) (lf 8707745990788493377558) (lf 335881)) (node (lf 4362477615) (lf 864776895597117468) (lf 4362477615) (lf 4362477615)) (node (lf 1044945627757707400) (lf 123157382692916) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388489) (lf 882796796832153638) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117110136348821) (lf 89620666974236) (lf 8560181054193896308774) (lf 117110136348821)) (node (lf 93696104703966975552176150) (lf 900806792127774750) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311307415701) (lf 1135017065582280776) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773485231) (lf 1130538759688732742) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8191210140077751713934) (lf 1008900885470511148) (lf 9076870070726705397868) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 918844280247222312) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 9298167937122211463254) (lf 1810587) (lf 1810587)) (node (lf 65428660084791) (lf 7305703361494888349704) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 57727649128457) (lf 1144026466477916236) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681079912863791333380) (lf 8855446056262632734764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 1130533258372415502) (lf 1925351) (lf 1925351)) (node (lf 3416479) (lf 8781478919489890746382) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3457297) (lf 9076689875064563744782) (lf 286725)) (node (lf 3154485291) (lf 123156241842254) (lf 3154485291) (lf 3154485291)) (node (lf 112713432342661) (lf 138550008840236) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 1130538755930636302) (lf 1925315) (lf 1925315))) (node (node (lf 109960357789828) (lf 3539285) (lf 9076843001849941131286) (lf 109960357789828)) (node (lf 7583703085) (lf 900805692616146972) (lf 7583703085) (lf 7583703085)) (node (lf 13758980235) (lf 7379562420672666271798) (lf 13758980235) (lf 13758980235)) (node (lf 131957033582792) (lf 1130522264866586662) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 954862087049461892) (lf 85767142006812) (lf 9003056034351061729318) (lf 954862087049461892)) (node (lf 105015777091735) (lf 8855355976573503766558) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406084) (lf 117661166649416) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144046262788374702) (lf 1071975468972752984) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12886196380) (lf 1144008874291871788) (lf 12886196380) (lf 12886196380)) (node (lf 12953559221) (lf 1080973869248479272) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 131956428636256) (lf 1728715) (lf 1728715)) (node (lf 140204310421719) (lf 7231952413996934955016) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1335443) (lf 3178789) (lf 8707601874500905631764) (lf 1335443)) (node (lf 97318390292645) (lf 1080981569252753494) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821735768159698950) (lf 109962840309806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 1130537656821645332) (lf 16443580645) (lf 16443580645))) (node (node (lf 13758734493) (lf 3228003) (lf 8781442902787499622436) (lf 13758734493)) (node (lf 12148170899) (lf 8855401011470265925660) (lf 12148170899) (lf 12148170899)) (node (lf 7449731087) (lf 12214452278) (lf 7449731087) (lf 7449731087)) (node (lf 62129722466349) (lf 1130512369932877872) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963870386419851410) (lf 864777994370547742) (lf 9076770958549554233392) (lf 963870386419851410)) (node (lf 1515577) (lf 9372080983420424912926) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 9371909871923351961676) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192107185) (lf 6051171642093026263048) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88255274378863047984037892) (lf 954870335466537012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309023) (lf 14227767336) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 1130485978969063432) (lf 15101305037) (lf 15101305037)) (node (lf 2072827) (lf 8781623031379431981064) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1613957) (lf 3424565) (lf 9076861015148939018260) (lf 1613957)) (node (lf 61026049777679) (lf 16912769148) (lf 61026049777679) (lf 61026049777679)) (node (lf 7047028807) (lf 8855446057362144362542) (lf 7047028807) (lf 7047028807)) (node (lf 7449927751) (lf 1071941933532561430) (lf 7449927751) (lf 7449927751))) (node (node (lf 86871016292486) (lf 3195253) (lf 7969885242734605287460) (lf 86871016292486)) (node (lf 99517816152213) (lf 1080950779504033822) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716473472877428808) (lf 9371864829330008408128) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 139104396091565) (lf 1044936279022436408) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1261056277933637640) (lf 94560953106467) (lf 8781623057767711047736) (lf 1261056277933637640)) (node (lf 12886417588) (lf 963865983540641832) (lf 12886417588) (lf 12886417588)) (node (lf 53332287348821) (lf 1080981565829988430) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880243) (lf 6493929528659879837704) (lf 16577880243) (lf 16577880243))) (node (node (lf 100617059360903) (lf 105564055650368) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 7895990184446622285868) (lf 1581121) (lf 1581121)) (node (lf 6375989279) (lf 1130531058946473992) (lf 6375989279) (lf 6375989279)) (node (lf 14093884496544365527102) (lf 7969669057857863204878) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 7969786155846221561878) (lf 10134560903)) (node (lf 8781505959783715651750) (lf 1144000075715117084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595147973) (lf 7896125296833490157620) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1130531060825522212) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3539325) (lf 8781442903887011250214) (lf 1220629)) (node (lf 1499191) (lf 98966650126366) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 139650862661696) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438291535) (lf 1130537660042870852) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1810589) (lf 548904) (lf 8560262136579375169606) (lf 1810589)) (node (lf 1466523) (lf 1080963973643681832) (lf 1466523) (lf 1466523)) (node (lf 761939) (lf 8855446078252865290324) (lf 761939) (lf 761939)) (node (lf 139104664330421) (lf 6494001586253917896712) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31338833174537) (lf 13423370312) (lf 31338833174537) (lf 31338833174537)) (node (lf 565315) (lf 954857684640317484) (lf 565315) (lf 565315)) (node (lf 876645) (lf 1130500273023090702) (lf 876645) (lf 876645)) (node (lf 139654890127584) (lf 8560036925811680657422) (lf 139654890127584) (lf 139654890127584))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 6051207677487115059220) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 1335374) (lf 15772000427) (lf 15772000427)) (node (lf 117111747289221) (lf 98967723868206) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1130494775867523092) (lf 1876069) (lf 1876069))) (node (node (lf 1171595) (lf 3277145) (lf 7231871364596804927524) (lf 1171595)) (node (lf 7583834161) (lf 963856087936253980) (lf 7583834161) (lf 7583834161)) (node (lf 7315497029) (lf 7896107283534492270646) (lf 7315497029) (lf 7315497029)) (node (lf 16040960235) (lf 1130533259983028262) (lf 16040960235) (lf 16040960235))) (node (node (lf 5838725143) (lf 1080953531236483100) (lf 7305739412282139934768) (lf 5838725143)) (node (lf 135802102669463) (lf 1080950779504345118) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 131954818023496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856946281) (lf 1130533264412213352) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15033958556) (lf 95668451000366) (lf 15033958556) (lf 15033958556)) (node (lf 12685058205) (lf 112155421147176) (lf 12685058205) (lf 12685058205)) (node (lf 1663131) (lf 139653010145376) (lf 1663131) (lf 1663131)) (node (lf 140204310323383) (lf 8707691939896383438856) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 7231952420594004721684) (lf 1409359877)) (node (lf 15906218155) (lf 15033172003) (lf 15906218155) (lf 15906218155)) (node (lf 127008023044231) (lf 112161863598126) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676933) (lf 792718756635082774) (lf 15906676933) (lf 15906676933))) (node (node (lf 112161730035850) (lf 3211625) (lf 7305739405685070168100) (lf 112161730035850)) (node (lf 8929043885775664726162) (lf 123155772080156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 647245) (lf 8855446061760190873654) (lf 647245) (lf 647245)) (node (lf 110016382146554406048989228) (lf 1130531061630828592) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1543675913) (lf 954849988058832926) (lf 9076861030542101807152) (lf 1543675913)) (node (lf 35737953558569) (lf 900814488306286632) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415255) (lf 9371954907919625748556) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175177961) (lf 7969633025762309292040) (lf 16175177961) (lf 16175177961))) (node (node (lf 125906229436549) (lf 12080144436) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341855) (lf 1144031961552699432) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 1130494775062216712) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 8781695088973470040072) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3391803) (lf 7231862349700968775702) (lf 1105927)) (node (lf 97318524510375) (lf 1144052854756982908) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259986953) (lf 131953073193006) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 747687708499165220) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206178758790) (lf 3162487) (lf 9076689887159191650340) (lf 783713206178758790)) (node (lf 103916265447573) (lf 7895981169550786134046) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 12885540928) (lf 14430150867) (lf 14430150867)) (node (lf 130307497500845) (lf 1130537659237564472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1286299) (lf 109964249595944) (lf 9003056044246666379320) (lf 1286299)) (node (lf 516139) (lf 1135002771930857512) (lf 516139) (lf 516139)) (node (lf 6510288981) (lf 15033172046) (lf 6510288981) (lf 6510288981)) (node (lf 68727329415253) (lf 8559964864919107715080) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 819750800901554310) (lf 1008911880586788928) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1441187619047702576) (lf 9297969755648862617644) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101321375) (lf 1130534357481406472) (lf 15101321375) (lf 15101321375)) (node (lf 17114718431) (lf 6789140487533087719438) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 7305739397988488773654) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 8264925057125391384604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595147913) (lf 12080234548) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040712) (lf 1130534359360454692) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46732801187861) (lf 3441023) (lf 7969822193439333613606) (lf 46732801187861)) (node (lf 30239992635415) (lf 8264961087021922041886) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530437) (lf 8855355999663247949896) (lf 119311307530437) (lf 119311307530437)) (node (lf 110621361578709332567834670) (lf 1044943975603830854) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10551960982613777399830) (lf 819749701120606252) (lf 9076861042636729712710) (lf 10551960982613777399830)) (node (lf 2056347) (lf 105558351282216) (lf 2056347) (lf 2056347)) (node (lf 1007711) (lf 9298239993616737894484) (lf 1007711) (lf 1007711)) (node (lf 1135041812513849524) (lf 8560036922513145774088) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 26940786647049) (lf 963882476215304259) (lf 26940786647049) (lf 26940786647049)) (node (lf 1614019) (lf 1135001672419491884) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 891797947900542990) (lf 942147) (lf 942147)) (node (lf 139654084690112) (lf 8560081961807954444302) (lf 139654084690112) (lf 139654084690112))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 8707538824106122330132) (lf 1335429)) (node (lf 8633859947400709554314) (lf 138551552344142) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670170696942895236) (lf 100067235512366) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 1130504671472320532) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3375457) (lf 8707610890496253411364) (lf 13624270987)) (node (lf 132504104607917) (lf 1134992876326469660) (lf 132504104607917) (lf 132504104607917)) (node (lf 15906480331) (lf 918834384776822838) (lf 15906480331) (lf 15906480331)) (node (lf 16040943787) (lf 1130538757541249062) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171532435) (lf 1134992876326379548) (lf 8781478938181588418608) (lf 118208171532435)) (node (lf 135802505322663) (lf 117658348077086) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106488855) (lf 963882476215320652) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913457) (lf 1071986464089030764) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 352291) (lf 11678277678) (lf 352291) (lf 352291)) (node (lf 16980091037) (lf 13690830888) (lf 16980091037) (lf 16980091037)) (node (lf 8389402717) (lf 139654889193596) (lf 8389402717) (lf 8389402717)) (node (lf 1144050111280365750) (lf 7305793433487435923464) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 8707691946493453205524) (lf 4630683653)) (node (lf 15906250925) (lf 1135030262339436640) (lf 15906250925) (lf 15906250925)) (node (lf 8486466154191170060422) (lf 1080959575597367342) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 882790749182656534) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154239499) (lf 3244397) (lf 8781478931584518651940) (lf 3154239499)) (node (lf 64325255864357) (lf 138548935098396) (lf 64325255864357) (lf 64325255864357)) (node (lf 925775) (lf 131953610063926) (lf 925775) (lf 925775)) (node (lf 132507057873069) (lf 1130534360165761072) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5972877321) (lf 1080953531370700830) (lf 9002893914660080746552) (lf 5972877321)) (node (lf 4362543157) (lf 1008900880973791272) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 138552156323916) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367919587504) (lf 6493920521460625080328) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1026919682161262724) (lf 1008906383028650038) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114341567) (lf 1144037459110920232) (lf 17114341567) (lf 17114341567)) (node (lf 16980353181) (lf 1130504670667014152) (lf 16980353181) (lf 16980353181)) (node (lf 14020088513050138345532) (lf 9076861008551869251592) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 8707601875600417259542) (lf 4764803079)) (node (lf 131403519221927) (lf 864776894657396764) (lf 131403519221927) (lf 131403519221927)) (node (lf 57730333745221) (lf 100067638165556) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 828752501791981604) (lf 15638257831) (lf 15638257831))) (node (node (lf 149536802717704) (lf 3187075) (lf 8707908128071660404772) (lf 149536802717704)) (node (lf 134702591025301) (lf 7379481342685233922078) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 117660629778496) (lf 14430134419) (lf 14430134419)) (node (lf 8855504637150434525356) (lf 972885282054144068) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1286173) (lf 5234819107) (lf 9003083065844430651448) (lf 1286173)) (node (lf 1548459) (lf 954862082686615592) (lf 1548459) (lf 1548459)) (node (lf 119311441764553) (lf 1135039055815114830) (lf 119311441764553) (lf 119311441764553)) (node (lf 13724936101522781798484) (lf 6493992579054663139336) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 8486322024707295297670) (lf 12886237248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575609) (lf 9371810775139363586092) (lf 12953575609) (lf 12953575609)) (node (lf 1843297) (lf 1130538755527983112) (lf 1843297) (lf 1843297)) (node (lf 17114833089) (lf 8560027918612425900046) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 8781478923887937257494) (lf 13356032135)) (node (lf 3288719405) (lf 98966515908636) (lf 3288719405) (lf 3288719405)) (node (lf 128107668906121) (lf 8855401024664405458996) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282160193960348811304) (lf 1130500274633703462) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 117110136283283) (lf 112161125400643) (lf 9002839861568947552294) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 864777995108745246) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510599237829) (lf 1008916274136858696) (lf 121510599237829) (lf 121510599237829)) (node (lf 140203907735783) (lf 1071965573368102982) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14966579351) (lf 94568939372588) (lf 9076861052532334362712) (lf 14966579351)) (node (lf 4362575901) (lf 12885426216) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 9372081013107238862932) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 9076545756577952743432) (lf 2023543) (lf 2023543))) (node (node (lf 57727112224777) (lf 1080976073842098252) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 8855401020266358947884) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1044920335231418382) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 7305739393590442262542) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 7231862348601457147924) (lf 1335431)) (node (lf 59927477723173) (lf 14228414548) (lf 59927477723173) (lf 59927477723173)) (node (lf 98531217821735768226848834) (lf 9371810776238875213870) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564549) (lf 972862741596012564) (lf 7852564549) (lf 7852564549))) (node (node (lf 13758734475) (lf 3514795) (lf 7305703376888051138596) (lf 13758734475)) (node (lf 131954281685164) (lf 116558702215196) (lf 131954281685164) (lf 131954281685164)) (node (lf 15906611405) (lf 954863182198456374) (lf 15906611405) (lf 15906611405)) (node (lf 68726792478797) (lf 1130504673351368752) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118209782210711) (lf 774708756708950046) (lf 7969885249331675054128) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 9371954882630858309662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 1144026463994495052) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584194609) (lf 1130538762238869612) (lf 7584194609) (lf 7584194609))) (node (node (lf 1400995) (lf 819754099167117364) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 131948912164904) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 1130481580922486792) (lf 8389369933) (lf 8389369933)) (node (lf 9372058511608756486326) (lf 7969885227341442498568) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 8707745989688981749780) (lf 11074084997)) (node (lf 26941189316623) (lf 16107462768) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933166964805) (lf 8265105211006091182126) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 972862741730230294) (lf 7986815079) (lf 7986815079))) (node (node (lf 43433863667727) (lf 3285391) (lf 7969876235535350530084) (lf 43433863667727)) (node (lf 93091568025198314593337364) (lf 864777994169024542) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 925773) (lf 109964048269376) (lf 925773) (lf 925773)) (node (lf 139104396091621) (lf 1130511270958104632) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5973155861) (lf 10603749406) (lf 8781541992974418231352) (lf 5973155861)) (node (lf 105565532897460) (lf 819750793317302312) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076770979996205891734) (lf 14227767374) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896691) (lf 8781316786604770230280) (lf 16577896691) (lf 16577896691))) (node (node (lf 88859811120685952419553314) (lf 1135007172595253302) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819226783) (lf 16912449576) (lf 12819226783) (lf 12819226783)) (node (lf 6510338079) (lf 1130512367248523272) (lf 6510338079) (lf 6510338079)) (node (lf 2089087) (lf 6051207674188580175886) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 6789149499130388987926) (lf 2617434119)) (node (lf 131404458746023) (lf 1008892084880736284) (lf 131404458746023) (lf 131404458746023)) (node (lf 5973286921) (lf 105565196386356) (lf 5973286921) (lf 5973286921)) (node (lf 16577781959) (lf 1130512369127571492) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013723795) (lf 3416479) (lf 6789194543922755797030) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 8855220868584682405918) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51133264076821) (lf 9371954901322555981888) (lf 51133264076821) (lf 51133264076821)) (node (lf 69826572574767) (lf 1062957274601717828) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1286293) (lf 123156241842216) (lf 8560262135479863541828) (lf 1286293)) (node (lf 1564843) (lf 900819985864507432) (lf 1564843) (lf 1564843)) (node (lf 119311374647496) (lf 1144052852273938510) (lf 119311374647496) (lf 119311374647496)) (node (lf 139104664576181) (lf 8560027915313891016712) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 57727112241189) (lf 1144019869408149568) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953526449) (lf 109962706092076) (lf 12953526449) (lf 12953526449)) (node (lf 15101305049) (lf 1130493675953225742) (lf 15101305049) (lf 15101305049)) (node (lf 16980517089) (lf 9076536752677232869390) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 598025) (lf 3178833) (lf 7969885235038023893014) (lf 598025)) (node (lf 7583703087) (lf 7822284264148849655836) (lf 7583703087) (lf 7583703087)) (node (lf 8560262138234951729288) (lf 9298167918430513791028) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992019110461640) (lf 1130511269750145062) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 117110136283269) (lf 783715955829489692) (lf 8560262118987189125158) (lf 117110136283269)) (node (lf 93696104730989123407757334) (lf 7896107270340352737310) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771093) (lf 1144024264971239496) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203773452463) (lf 1044953871208480856) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12953313437) (lf 1008913530458210348) (lf 9076897092324469669996) (lf 12953313437)) (node (lf 8389107765) (lf 109956397858856) (lf 8389107765) (lf 8389107765)) (node (lf 1827027) (lf 131955757547606) (lf 1827027) (lf 1827027)) (node (lf 69826975162455) (lf 7969786148149640167432) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 57728185999369) (lf 1144026463994478659) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115941660810297348) (lf 123156845821996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 1071941932995690510) (lf 1990887) (lf 1990887)) (node (lf 3449251) (lf 9002839848374808018958) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3178773) (lf 8781623034677966864398) (lf 548869)) (node (lf 7181033515) (lf 131948912164931) (lf 7181033515) (lf 7181033515)) (node (lf 125908377215173) (lf 139649520484396) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 698140415546802196) (lf 1925283) (lf 1925283))) (node (node (lf 109960357789828) (lf 3359063) (lf 9076861016248450646038) (lf 109960357789828)) (node (lf 4362477609) (lf 109961632350236) (lf 4362477609) (lf 4362477609)) (node (lf 15772246155) (lf 8265006136212335362102) (lf 15772246155) (lf 15772246155)) (node (lf 131957033566408) (lf 1044926383417786406) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 954862087519248516) (lf 954852741669879836) (lf 9076843010646034153510) (lf 954862087519248516)) (node (lf 135802505339063) (lf 112160789856286) (lf 135802505339063) (lf 135802505339063)) (node (lf 8117540287063797563540) (lf 9371909869724328706120) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144046262788341934) (lf 1130534362850115672) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 15033680028) (lf 819750800632234030) (lf 15033680028) (lf 15033680028)) (node (lf 12953559213) (lf 13422362664) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 9298240000213807661152) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 7305739390291907379208) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1597587) (lf 3195173) (lf 6789194534027151147028) (lf 1597587)) (node (lf 11879686315) (lf 1080981571400237142) (lf 11879686315) (lf 11879686315)) (node (lf 127008023060679) (lf 7896125293534955274286) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 1130538756333289492) (lf 15638241477) (lf 15638241477))) (node (node (lf 94568470102148) (lf 3260771) (lf 9002803831672416895012) (lf 94568470102148)) (node (lf 16308936883) (lf 117658213859356) (lf 16308936883) (lf 16308936883)) (node (lf 61028197523471) (lf 8855401025763917086774) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792429645) (lf 972874286937866288) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 963870385950048390) (lf 918823944785068062) (lf 8707908134668730171440) (lf 963870385950048390)) (node (lf 35737953558581) (lf 783720896249823272) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881943) (lf 8855446073854818779212) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175194345) (lf 6124958618387998687240) (lf 16175194345) (lf 16175194345))) (node (node (lf 88255274414891845003001860) (lf 963869287243235380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 1008923970718318632) (lf 8523341879) (lf 8523341879)) (node (lf 16980386013) (lf 738675560167014408) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 9002983960264349253640) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 6125057705276382412822) (lf 11074183301)) (node (lf 91276186993368266130636814) (lf 16912449603) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 4899528713) (lf 123156980039726) (lf 4899528713) (lf 4899528713)) (node (lf 7449927719) (lf 1130534358420930582) (lf 7449927719) (lf 7449927719))) (node (node (lf 95667109314694) (lf 3228021) (lf 8560181053094384680996) (lf 95667109314694)) (node (lf 134702322573477) (lf 10603528222) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 954868679756595264) (lf 1728595) (lf 1728595)) (node (lf 132507057627309) (lf 1130531062167699512) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1261056277933621256) (lf 94568939094056) (lf 9002983986652628320312) (lf 1261056277933621256)) (node (lf 516157) (lf 1008901980485435432) (lf 516157) (lf 516157)) (node (lf 5973401685) (lf 14362001486) (lf 5973401685) (lf 5973401685)) (node (lf 16309182643) (lf 6789077433839769534472) (lf 16309182643) (lf 16309182643))) (node (node (lf 127005875364007) (lf 105558351306816) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806208975238779568176) (lf 8264925065921484406828) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8523603999) (lf 1062934733338279944) (lf 8523603999) (lf 8523603999)) (node (lf 115457101795695841518534718) (lf 9076473702282449567758) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 8560081966206000955414) (lf 11208302727)) (node (lf 8781442908838841073806) (lf 8264916049926136627228) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 110514274869385) (lf 8855355988668131672116) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454227529) (lf 1062939682415673380) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3557007381) (lf 3359103) (lf 9002803832771928522790) (lf 3557007381)) (node (lf 31339772698647) (lf 7379517371482252951582) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 9372081002112122585152) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826438291503) (lf 1130538759554515012) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14832345237) (lf 1597480) (lf 8781623065464292442182) (lf 14832345237)) (node (lf 2056371) (lf 12214255656) (lf 2056371) (lf 2056371)) (node (lf 1007709) (lf 123159530176596) (lf 1007709) (lf 1007709)) (node (lf 134705544077493) (lf 6789149491433807593480) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 57728185999399) (lf 112155421147171) (lf 57728185999399) (lf 57728185999399)) (node (lf 581699) (lf 963864884029276204) (lf 581699) (lf 581699)) (node (lf 843843) (lf 1130504671069667342) (lf 843843) (lf 843843)) (node (lf 139654890127552) (lf 6789194530728616263694) (lf 139654890127552) (lf 139654890127552))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 6493929535256949604372) (lf 1106053)) (node (lf 11745452171) (lf 639043) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172896167502018) (lf 819750794927980590) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 792718756500865044) (lf 7315726437) (lf 7315726437))) (node (node (lf 1400971) (lf 3359067) (lf 7305658340891777351716) (lf 1400971)) (node (lf 106114751783085) (lf 1008892084881047580) (lf 106114751783085) (lf 106114751783085)) (node (lf 7315628109) (lf 8265042165009354391606) (lf 7315628109) (lf 7315628109)) (node (lf 15906726091) (lf 1071947981182058534) (lf 15906726091) (lf 15906726091))) (node (node (lf 5838921751) (lf 1080949679992627228) (lf 7969822198936891752496) (lf 5838921751)) (node (lf 100617327796375) (lf 10603839518) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834291348) (lf 138551887888456) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7584211053) (lf 1130534363923857512) (lf 7584211053) (lf 7584211053))) (node (node (lf 1335331) (lf 1008901984982138926) (lf 1335331) (lf 1335331)) (node (lf 16980091061) (lf 954875276826345512) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956932425629850) (lf 9372081019704308629600) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310192311) (lf 8781478916191355863048) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 7305739396888977145876) (lf 2483101701)) (node (lf 11879686309) (lf 15033720928) (lf 11879686309) (lf 11879686309)) (node (lf 1035945575462789314) (lf 954858784151945262) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676901) (lf 1130500273559961622) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828892453683332) (lf 3309929) (lf 7969822192339821985828) (lf 918828892453683332)) (node (lf 1482805) (lf 9298167905236374257692) (lf 1482805) (lf 1482805)) (node (lf 647241) (lf 123157516910646) (lf 647241) (lf 647241)) (node (lf 110016824881924623630434348) (lf 1062946279485440048) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 3825393685) (lf 963877533244899358) (lf 7305793459875714990136) (lf 3825393685)) (node (lf 4362543159) (lf 918828887084204072) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164807) (lf 131955086458956) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507057856689) (lf 8559928836122088685576) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 810742502000967812) (lf 1144013269854871604) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575607) (lf 1080987063388209192) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 792718755695558664) (lf 14832803997) (lf 14832803997)) (node (lf 14020088513050675347548) (lf 9003056017858387312648) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1006706695) (lf 3473723) (lf 7305649325995941199894) (lf 1006706695)) (node (lf 97318524510351) (lf 7895918118056491204636) (lf 97318524510351) (lf 97318524510351)) (node (lf 5973286981) (lf 138550143057966) (lf 5973286981) (lf 5973286981)) (node (lf 16040927463) (lf 1130494776941264932) (lf 16040927463) (lf 16040927463))) (node (node (lf 122889) (lf 3252619) (lf 8560262117887677497380) (lf 122889)) (node (lf 134702859493557) (lf 8264916051025648255006) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309199059) (lf 1135012667535769664) (lf 16309199059) (lf 16309199059)) (node (lf 139104127393965) (lf 1130538758749208632) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1302683) (lf 112155286634531) (lf 9076843020541638803512) (lf 1302683)) (node (lf 94905178124558540946620442) (lf 1144009971319816232) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288969) (lf 1135030259721961550) (lf 6510288969) (lf 6510288969)) (node (lf 64329148440629) (lf 8707538817509052563464) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1035927981531652258) (lf 1008913531800387648) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1441187619047669808) (lf 8265006130714777223212) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 17114587351) (lf 1098963530357309448) (lf 17114587351) (lf 17114587351)) (node (lf 9408965512754617893054) (lf 7231862345302922264590) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 7969822184643240591382) (lf 13355835527)) (node (lf 1450033) (lf 95667980976156) (lf 1450033) (lf 1450033)) (node (lf 128107668906181) (lf 1144013269854961716) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960349040680) (lf 1130537657895387172) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 83418980840616371454885892) (lf 3473791) (lf 8560118003799113007142) (lf 83418980840616371454885892)) (node (lf 65424633258007) (lf 8855256897381701435422) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771155) (lf 112163608428616) (lf 134704738771155) (lf 134704738771155)) (node (lf 110620845065368920025317422) (lf 1130531063107223622) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10551960982613777399822) (lf 864785697394393132) (lf 8707908156658962727000) (lf 10551960982613777399822)) (node (lf 9224227824150015983770) (lf 954868679756480552) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778267) (lf 9372026969911710318676) (lf 778267) (lf 778267)) (node (lf 1103514964915290292) (lf 8707610875103090622472) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 57727649128485) (lf 1008918477656555596) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630403) (lf 8855392013067104190508) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1130512367651176462) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 138554573062336) (lf 8781442890692871716878) (lf 138554573062336) (lf 138554573062336))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 6125057704176870785044) (lf 1597573)) (node (lf 1417261) (lf 139648916504654) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 8265006131814288850990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 1130511268542185492) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624500363) (lf 3408225) (lf 9002758795676143108132) (lf 13624500363)) (node (lf 105564995961004) (lf 1144000075715428380) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306960629957) (lf 7896125297933001785398) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 828759092217905179) (lf 15772246187) (lf 15772246187))) (node (node (lf 118209782145171) (lf 1144003926019784732) (lf 9002839867066505691184) (lf 118209782145171)) (node (lf 135801968320663) (lf 9371909846634584522782) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254295) (lf 1008918473160114252) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584210993) (lf 1130534364192292972) (lf 7584210993) (lf 7584210993))) (node (node (lf 417827) (lf 11677491246) (lf 417827) (lf 417827)) (node (lf 9298023808193998979228) (lf 1144026463994478632) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510321693) (lf 137997836312584) (lf 6510321693) (lf 6510321693)) (node (lf 1144050111280234678) (lf 7969876220142187741192) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4630814725) (lf 3457321) (lf 8781478922788425629716) (lf 4630814725)) (node (lf 15906218149) (lf 1144037461594194016) (lf 15906218149) (lf 15906218149)) (node (lf 1035945575395639430) (lf 11677581358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074085041038983332) (lf 1130511268676403222) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3154370575) (lf 3162479) (lf 9002839860469435924516) (lf 3154370575)) (node (lf 64325255864341) (lf 139648446742556) (lf 64325255864341) (lf 64325255864341)) (node (lf 630857) (lf 138550679928886) (lf 630857) (lf 630857)) (node (lf 139104127639757) (lf 1130537658700693552) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5973155863) (lf 1080950779504255006) (lf 9076680890955053170744) (lf 5973155863)) (node (lf 3825639465) (lf 1080958476085461032) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571270) (lf 139651667968076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913395) (lf 6789068426640514777096) (lf 7986913395) (lf 7986913395))) (node (node (lf 1368103) (lf 1080963977066709046) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 16107044904) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 882790748243132424) (lf 6510338135) (lf 6510338135)) (node (lf 114852565098911132447113276) (lf 6051198666989325418510) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 8781388851895389683734) (lf 1543626759)) (node (lf 131403519221903) (lf 900805692213231644) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933166948361) (lf 864790089736650804) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 1130504672546062372) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 3219847) (lf 9003056033251550101540) (lf 1543675923)) (node (lf 134702322458773) (lf 783713201815928862) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 9371909865326282195008) (lf 16309182611) (lf 16309182611)) (node (lf 9298226494919463764140) (lf 1130522266879852612) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1279055281468424212) (lf 10939383848) (lf 9076870042139403075640) (lf 1279055281468424212)) (node (lf 1548443) (lf 963869282075574312) (lf 1548443) (lf 1548443)) (node (lf 123709622509769) (lf 1144046255204073550) (lf 123709622509769) (lf 123709622509769)) (node (lf 13724936101522781798452) (lf 6789140484234552836104) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 26940786663461) (lf 12885450816) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575601) (lf 7527172396562072010796) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457348696) (lf 698140415144149006) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114734817) (lf 8707601871202370748430) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 7305658333200028598407) (lf 3260743) (lf 9002839852772854530070) (lf 7305658333200028598407)) (node (lf 62125695688749) (lf 7896026204447548293148) (lf 62125695688749) (lf 62125695688749)) (node (lf 1044953874296258756) (lf 117659824472116) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282160193960214593576) (lf 828753601303609382) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 99516339626117) (lf 1335363) (lf 9076626837863919976486) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 8265006123018195828766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007239381) (lf 1080973869248528456) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192058031) (lf 1130534361642156102) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14966579343) (lf 954857689941966892) (lf 8781713156148537688168) (lf 14966579343)) (node (lf 8389140541) (lf 1135012667535654952) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 8855446079352376918102) (lf 1810635) (lf 1810635)) (node (lf 69826975260759) (lf 6789194527430081380360) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 31339370061833) (lf 13691543628) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115943860034904130) (lf 117659287601196) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 1130531059349127182) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 7969822180245194080270) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 7305649324896429572116) (lf 1597575)) (node (lf 11068316686594672508964) (lf 14227767363) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 98530627489893313900199942) (lf 900815588220796974) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564517) (lf 1130531059751780372) (lf 7852564517) (lf 7852564517))) (node (node (lf 11611119749) (lf 3539297) (lf 7969786163542802956324) (lf 11611119749)) (node (lf 1466419) (lf 9298113862040845713436) (lf 1466419) (lf 1466419)) (node (lf 1062970472097464516) (lf 963870381587415094) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792478765) (lf 882802294390292528) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118209782145159) (lf 783715955963707422) (lf 8560181059691454447664) (lf 118209782145159)) (node (lf 9076626847213796245654) (lf 131951999451166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 8855392030659290234956) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584161841) (lf 1130537662861443182) (lf 7584161841) (lf 7584161841))) (node (node (lf 1466531) (lf 864790095440904244) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 639016) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 698139315229851656) (lf 6241755165) (lf 6241755165)) (node (lf 2056315) (lf 8560181037701221892104) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 7969885233938512265236) (lf 13221568645)) (node (lf 61026184060967) (lf 16107044931) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259987013) (lf 8855401021365870575662) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 1130531059885998102) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911371) (lf 3309935) (lf 8560172045895129923620) (lf 96217938911371)) (node (lf 101716973740197) (lf 900806791724859422) (lf 101716973740197) (lf 101716973740197)) (node (lf 794697) (lf 8265060184905422045248) (lf 794697) (lf 794697)) (node (lf 132507057823949) (lf 1130512370469748792) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5973155849) (lf 1134996726899245086) (lf 9002902921859335503928) (lf 5973155849)) (node (lf 105565532897460) (lf 864786790262095912) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798002144061472918) (lf 1135023662652096590) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662547) (lf 9002677715489687502856) (lf 16443662547) (lf 16443662547))) (node (node (lf 88859811084653856798556166) (lf 1144014371850010678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325167) (lf 17046683688) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 972862740790706184) (lf 8523604055) (lf 8523604055)) (node (lf 69826975227967) (lf 6493929531958414721038) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4764917767) (lf 3506497) (lf 8560036930209727168534) (lf 4764917767)) (node (lf 131403384938639) (lf 1080949679992406044) (lf 131403384938639) (lf 131403384938639)) (node (lf 7047028745) (lf 7822320306140008218676) (lf 7047028745) (lf 7047028745)) (node (lf 16577781927) (lf 972867689868099620) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161207443) (lf 3441021) (lf 7305703377987562766374) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 95668115193886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610181) (lf 131954281152576) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856700463) (lf 1130533261996294212) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12684861589) (lf 123158389325864) (lf 8707836088069808390212) (lf 12684861589)) (node (lf 1564827) (lf 100060793061416) (lf 1564827) (lf 1564827)) (node (lf 123159866687688) (lf 8855401042256591503444) (lf 123159866687688) (lf 123159866687688)) (node (lf 134706483601589) (lf 8707601867903835865096) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 31339370061863) (lf 1144019866924638272) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953526449) (lf 9371846803936382615596) (lf 12953526449) (lf 12953526449)) (node (lf 1843421) (lf 747682759824424974) (lf 1843421) (lf 1843421)) (node (lf 16980517057) (lf 6494001589552452780046) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 4899282953) (lf 3244369) (lf 8560181045397803286550) (lf 4899282953)) (node (lf 3288703017) (lf 8855301932278463594524) (lf 3288703017) (lf 3288703017)) (node (lf 1044953874296258696) (lf 131953475846196) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131957033582820) (lf 891803996086911014) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 810733704834072708) (lf 810737553593761820) (lf 8707836071577133973542) (lf 810733704834072708)) (node (lf 101717107957927) (lf 109961766567966) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 8265096218100487585864) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144046262788374758) (lf 1130531064315183192) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 15100797085) (lf 1080958479508570156) (lf 15100797085) (lf 15100797085)) (node (lf 4094009373) (lf 954873077803057192) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 9372026971011221946454) (lf 1827019) (lf 1827019)) (node (lf 69826975162423) (lf 8560081958509419560968) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 89462576903014139050622984) (lf 116553870327875) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 97926681115943859833552900) (lf 9298167914032467279916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1130534357884059662) (lf 1892547) (lf 1892547)) (node (lf 3514795) (lf 9076626824669780443150) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548871) (lf 3375385) (lf 9076770939857856561166) (lf 548871)) (node (lf 11745468587) (lf 131954482479182) (lf 11745468587) (lf 11745468587)) (node (lf 117111478853765) (lf 9372080991117006307372) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 1130493676355878932) (lf 1990819) (lf 1990819))) (node (node (lf 13422895238) (lf 3424599) (lf 6494001601647080685604) (lf 13422895238)) (node (lf 62126769446953) (lf 7896125283639350624284) (lf 62126769446953) (lf 62126769446953)) (node (lf 1053954476615417994) (lf 105565330604086) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 1130531060959739942) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 954848888547205148) (lf 9076861025044543668262) (lf 1237015)) (node (lf 101717107859607) (lf 963857187447881758) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406036) (lf 123158724870216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144045712696983726) (lf 1130537661385048152) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 123158188507292) (lf 864786796906020910) (lf 123158188507292) (lf 123158188507292)) (node (lf 16980123837) (lf 1135017065582231592) (lf 16980123837) (lf 16980123837)) (node (lf 1728667) (lf 9372026976508780085344) (lf 1728667) (lf 1728667)) (node (lf 135805995245751) (lf 7969822176946659196936) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 7969786154746709934100) (lf 7158066364012550996100)) (node (lf 11611234469) (lf 14362632278) (lf 11611234469) (lf 11611234469)) (node (lf 118210990497927) (lf 8265060175009817395246) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 738675561106538518) (lf 15638241445) (lf 15638241445))) (node (node (lf 112160656146564) (lf 3309923) (lf 9076590807967389319204) (lf 112160656146564)) (node (lf 12282388627) (lf 9371909845535072895004) (lf 12282388627) (lf 12282388627)) (node (lf 6510207053) (lf 117659958689846) (lf 6510207053) (lf 6510207053)) (node (lf 68726792233005) (lf 1130522265537675312) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870386419851398) (lf 89620801503262) (lf 8781695110963702595632) (lf 963870386419851398)) (node (lf 31339772813353) (lf 810742494416699432) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415303) (lf 123158993305676) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192074417) (lf 6493893499862860808200) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 99517413499013) (lf 1008905283517022260) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 1080981565829988392) (lf 4228243487) (lf 4228243487)) (node (lf 15101304989) (lf 1130493675550572552) (lf 15101304989) (lf 15101304989)) (node (lf 2056435) (lf 9076770936559321677832) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 6493992586751244533782) (lf 13221666949)) (node (lf 91277957943850287122169870) (lf 17046986878) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57730333745223) (lf 9298167915131978907694) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 1107970730551590934) (lf 7986798663) (lf 7986798663))) (node (node (lf 95668115988618) (lf 3277173) (lf 8707755005684329529380) (lf 95668115988618)) (node (lf 134702322573461) (lf 6420241643651337650206) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 1008911876090347584) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590605) (lf 1130533261190987832) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 237595) (lf 105564055535656) (lf 9076770962947600744504) (lf 237595)) (node (lf 499755) (lf 1080959575597105192) (lf 499755) (lf 499755)) (node (lf 6510288983) (lf 1144031961552699470) (lf 6510288983) (lf 6510288983)) (node (lf 9224480056519836713138) (lf 7305586267904576503816) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 127005338427527) (lf 954868679756505152) (lf 127005338427527) (lf 127005338427527)) (node (lf 11806208975238779568176) (lf 95669054717996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321431) (lf 1130533257969762312) (lf 15101321431) (lf 15101321431)) (node (lf 17114783983) (lf 6125057700878335901710) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 9076590800270807924758) (lf 13355786375)) (node (lf 8781505959783715651726) (lf 94568469331996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107668906183) (lf 963869282075787316) (lf 128107668906183) (lf 128107668906183)) (node (lf 57731139051561) (lf 1130533259848810532) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5704491029) (lf 3383707) (lf 9076590809066900946982) (lf 5704491029)) (node (lf 65424767508519) (lf 7527091324072197799966) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 918844280381472840) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438094895) (lf 972886381565771846) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1302559) (lf 138549404860456) (lf 9076770970644182138950) (lf 1302559)) (node (lf 1400987) (lf 900825483422728232) (lf 1400987) (lf 1400987)) (node (lf 761883) (lf 9371954912317672259668) (lf 761883) (lf 761883)) (node (lf 1135041812513980628) (lf 7231871349203642138632) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 57727112241161) (lf 112155421147203) (lf 57727112241161) (lf 57727112241161)) (node (lf 614467) (lf 1008900880974069804) (lf 614467) (lf 614467)) (node (lf 942187) (lf 882790748645785614) (lf 942187) (lf 942187)) (node (lf 139654889996480) (lf 7305703364793423233038) (lf 139654889996480) (lf 139654889996480))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 6789077440436839301140) (lf 1138821)) (node (lf 15772016811) (lf 1597518) (lf 15772016811) (lf 15772016811)) (node (lf 7822338331541218279556) (lf 7896026214343152943150) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 1130500273425743892) (lf 7852597349) (lf 7852597349))) (node (node (lf 1663115) (lf 3391835) (lf 7969741127546529169444) (lf 1663115)) (node (lf 132503030849709) (lf 1080949679992717340) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886871749) (lf 109963377180726) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 1130534359494672422) (lf 15906726059) (lf 15906726059))) (node (node (lf 47832447049751) (lf 10940022812) (lf 8560118009296671146032) (lf 47832447049751)) (node (lf 135801968418983) (lf 116558836432926) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 139651399532616) (lf 1761367) (lf 1761367)) (node (lf 62129856946225) (lf 1130537662458789992) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 303139) (lf 1008913530592428078) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 1008918473160097832) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 138554572243056) (lf 1810525) (lf 1810525)) (node (lf 135805189939383) (lf 9002839845076273135624) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 7969822183543728963604) (lf 4630585349)) (node (lf 130304007577765) (lf 15033172035) (lf 130304007577765) (lf 130304007577765)) (node (lf 963880284776317062) (lf 963865983540903982) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547845) (lf 828747553654112278) (lf 16443547845) (lf 16443547845))) (node (node (lf 112161730035844) (lf 3178861) (lf 8560118002699601379364) (lf 112161730035844)) (node (lf 64324987412517) (lf 9371954881531346681884) (lf 64324987412517) (lf 64324987412517)) (node (lf 7584096335) (lf 9298167919530025418806) (lf 7584096335) (lf 7584096335)) (node (lf 110016824881924623227781164) (lf 1130533260654116912) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5972877333) (lf 1008895937332641822) (lf 7969876246530466807864) (lf 5972877333)) (node (lf 3825655849) (lf 94563234840616) (lf 3825655849) (lf 3825655849)) (node (lf 118211661586583) (lf 9298239989218691383372) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175177905) (lf 8707502788712033533960) (lf 16175177905) (lf 16175177905))) (node (node (lf 1026919682631049378) (lf 864791194952532022) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575599) (lf 15033172008) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 1130500272620437512) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347516) (lf 9076842994153359736840) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 7969732112650693017622) (lf 1543577607)) (node (lf 105015240155303) (lf 86871887822876) (lf 105015240155303) (lf 105015240155303)) (node (lf 7047028805) (lf 139649654702126) (lf 7047028805) (lf 7047028805)) (node (lf 16577798375) (lf 792723704772952100) (lf 16577798375) (lf 16577798375))) (node (node (lf 401423) (lf 3277175) (lf 8707836070477622345764) (lf 401423)) (node (lf 101716973625493) (lf 94568603549726) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 8855392024062220468288) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167116) (lf 891820488761327684) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1269907) (lf 112161125400616) (lf 9003074058645175894072) (lf 1269907)) (node (lf 1564861) (lf 900818886352863272) (lf 1564861) (lf 1564861)) (node (lf 12691792317210438565960) (lf 1144037459110920270) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 68727329300565) (lf 9076473698983914684424) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1035923583015338118) (lf 1080969474624847936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1441187618913452080) (lf 105564659515436) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 14967038111) (lf 1130537656016338952) (lf 14967038111) (lf 14967038111)) (node (lf 17114833137) (lf 7305649321597894688782) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 8560117995003019984918) (lf 11208417415)) (node (lf 26941189365801) (lf 7084360458003596869660) (lf 26941189365801) (lf 26941189365801)) (node (lf 119310502109321) (lf 8265096207105371308084) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807456308923179341512744) (lf 1130538757407031332) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 99516339626131) (lf 3506559) (lf 8707691956389057855526) (lf 99516339626131)) (node (lf 65425170161703) (lf 100066161770526) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704470319301) (lf 954873077803106376) (lf 134704470319301) (lf 134704470319301)) (node (lf 140203907735787) (lf 1062958374113345606) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671546511) (lf 864785690951942188) (lf 9003056061838852423768) (lf 10671546511)) (node (lf 4362575925) (lf 1008911876090232872) (lf 4362575925) (lf 4362575925)) (node (lf 104576584825608356753915930) (lf 138552693194836) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298262528114529304756) (lf 8781397851398063046664) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 31338833158153) (lf 1008918479804039244) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663171) (lf 116559775957036) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 972862741193359374) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 9076590795872761413646) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 6493992585651732906004) (lf 1138823)) (node (lf 59926403964965) (lf 139646433083459) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630279) (lf 8855301942174068244526) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 891797948303196180) (lf 7315693637) (lf 7315693637))) (node (node (lf 11611119755) (lf 3440993) (lf 6789194542823244169252) (lf 11611119755)) (node (lf 1080969475564880044) (lf 8265096193911231774748) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14832738501) (lf 8265060179407863906358) (lf 14832738501) (lf 14832738501)) (node (lf 9224444023324234301610) (lf 828759098861748272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615985488007) (lf 1144000075715338268) (lf 9076626843361478115376) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 123155906297886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1080976068271784012) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584194665) (lf 1130537662727225452) (lf 7584194665) (lf 7584194665))) (node (node (lf 1351843) (lf 1135002774548742190) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 117653516173352) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 138004682096667) (lf 8389369941) (lf 8389369941)) (node (lf 1112522164304265398) (lf 8560172030501967134728) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1122437) (lf 3375405) (lf 9002839851673342902292) (lf 1122437)) (node (lf 8707709976289488486564) (lf 1144037463741677664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646665) (lf 1135002771931119662) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 891797948437413910) (lf 1892455) (lf 1892455))) (node (node (lf 5301854223) (lf 3211631) (lf 9076626836764408348708) (lf 5301854223)) (node (lf 64324987297813) (lf 9372080982320913285148) (lf 64324987297813) (lf 64324987297813)) (node (lf 7584096333) (lf 9372080996614564446262) (lf 7584096333) (lf 7584096333)) (node (lf 139104127639725) (lf 1107982275759226928) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3825377289) (lf 10603487262) (lf 7969885253729721565240) (lf 3825377289)) (node (lf 4362543145) (lf 11543085096) (lf 4362543145) (lf 4362543145)) (node (lf 8191327264458147414166) (lf 963886874261880910) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852679219) (lf 7969660047360073564168) (lf 7852679219) (lf 7852679219))) (node (node (lf 30239724216359) (lf 12215148598) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292319) (lf 1135039055815114792) (lf 12819292319) (lf 12819292319)) (node (lf 6510338127) (lf 1130511267736879112) (lf 6510338127) (lf 6510338127)) (node (lf 16980549869) (lf 6789068429939049660430) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 9076536757075279380502) (lf 2617368583)) (node (lf 96218744414351) (lf 954848888546983964) (lf 96218744414351) (lf 96218744414351)) (node (lf 57729259970569) (lf 7822284277342989189172) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1130511269615927332) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3375485) (lf 9076843009546522525732) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 7895990176750040891422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 123158187999296) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1957999) (lf 1044942876092203076) (lf 1957999) (lf 1957999))) (node (node (lf 10478164998020038606868) (lf 13086867496) (lf 7969885260326791331908) (lf 10478164998020038606868)) (node (lf 2056381) (lf 1008905279020367912) (lf 2056381) (lf 2056381)) (node (lf 123709622493385) (lf 16912449614) (lf 123709622493385) (lf 123709622493385)) (node (lf 13724904574675183108148) (lf 7231862342004387381256) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31338833174565) (lf 1135012670153392192) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581247) (lf 900814488709169196) (lf 1581247) (lf 1581247)) (node (lf 15101321433) (lf 1130485979371716622) (lf 15101321433) (lf 15101321433)) (node (lf 17114734785) (lf 8781388847497343172622) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 1122313) (lf 3293511) (lf 9076626829067826954262) (lf 1122313)) (node (lf 3288719401) (lf 8264961085922410414108) (lf 3288719401) (lf 3288719401)) (node (lf 972888033719779464) (lf 9371909858729212428340) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132506789404873) (lf 1130504672680280102) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117108525670533) (lf 734173611149213724) (lf 7969885243834116915238) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 105563719991326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771141) (lf 13422411848) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203907735727) (lf 1130537660177088582) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 105014031999119) (lf 963864889196724268) (lf 9076861061328427384936) (lf 105014031999119)) (node (lf 4094074925) (lf 1144019866924613672) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 123159664394326) (lf 2056413) (lf 2056413)) (node (lf 69826975260727) (lf 7231916385199915925512) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 57728186064937) (lf 13690830915) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926090784102505085681668) (lf 9371909854331165917228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876131) (lf 1062934733740933134) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 8560117990604973473806) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 7969732111551181389844) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 1135023665269669972) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217785703672605851654) (lf 7822320302841473335342) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 1130533258775068692) (lf 6778560549) (lf 6778560549))) (node (node (lf 13758603397) (lf 3162467) (lf 8560081973902582349860) (lf 13758603397)) (node (lf 3691421747) (lf 9371900838335818137628) (lf 3691421747) (lf 3691421747)) (node (lf 7449731143) (lf 1008906378532208694) (lf 7449731143) (lf 7449731143)) (node (lf 68727060930637) (lf 1130511270421233712) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 819742003734659206) (lf 819744752982736926) (lf 9076689893756261417008) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 138549069316126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 8855401037858544992332) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507192107241) (lf 1130538762373087342) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1351717) (lf 107214463942708) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 1008922871206674472) (lf 8523358271) (lf 8523358271)) (node (lf 8389369885) (lf 1130484879457419272) (lf 8389369885) (lf 8389369885)) (node (lf 1024123) (lf 8560262102494514708488) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1220741) (lf 3457327) (lf 8781623037976501747732) (lf 1220741)) (node (lf 61026184060943) (lf 1135039058432458864) (lf 61026184060943) (lf 61026184060943)) (node (lf 40136939708425) (lf 117659421818926) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 1062934734277804054) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911367) (lf 3482023) (lf 8707745998485074772004) (lf 96217938911367)) (node (lf 101716973740181) (lf 86866653413406) (lf 101716973740181) (lf 101716973740181)) (node (lf 925769) (lf 112163071557696) (lf 925769) (lf 925769)) (node (lf 132507057823917) (lf 972878684984377400) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1261038683465875464) (lf 1134993975838007326) (lf 9076689898154307928120) (lf 1261038683465875464)) (node (lf 12416630964) (lf 900815587817930792) (lf 12416630964) (lf 12416630964)) (node (lf 9076798001593970114710) (lf 1144030862041055310) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662515) (lf 6051207670890045292552) (lf 16443662515) (lf 16443662515))) (node (node (lf 88859811120682653817520134) (lf 1144014369366499382) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325151) (lf 1144052852273938472) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 1130522262853320712) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902529118) (lf 6789077437138304417806) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 6789194535126662774806) (lf 4765048839)) (node (lf 131404458745999) (lf 10469310492) (lf 131404458745999) (lf 131404458745999)) (node (lf 57730333745161) (lf 8265042163909842763828) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 1130522264732368932) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161436819) (lf 3473789) (lf 7969786164642314584102) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 9297942726354516951070) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 9298239982621621616704) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438324303) (lf 1071964473856475204) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14832345237) (lf 131952334995496) (lf 8707908145663846449220) (lf 14832345237)) (node (lf 2056383) (lf 963870381587218472) (lf 2056383) (lf 2056383)) (node (lf 123159866671304) (lf 117661971955796) (lf 123159866671304) (lf 123159866671304)) (node (lf 139104664461525) (lf 8781388844198808289288) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26940786663433) (lf 13422362659) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581241) (lf 8265060173910305767468) (lf 1581241) (lf 1581241)) (node (lf 1843417) (lf 1130494775464869902) (lf 1843417) (lf 1843417)) (node (lf 16980385985) (lf 6789149494732342476814) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 4899282953) (lf 3391829) (lf 8560262110191096102934) (lf 4899282953)) (node (lf 4362477613) (lf 105563585773596) (lf 4362477613) (lf 4362477613)) (node (lf 1044953874296242312) (lf 138550545711156) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080992019110461640) (lf 1130512369261789222) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 954848892909928580) (lf 864780749122306076) (lf 8781623047872106397734) (lf 954848892909928580)) (node (lf 101717107957911) (lf 918821190637289502) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 116561655005256) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372026984762366017710) (lf 1062968269717995608) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 15101075615) (lf 11544059948) (lf 15101075615) (lf 15101075615)) (node (lf 8389107757) (lf 963880277192015912) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 138552827412566) (lf 2056415) (lf 2056415)) (node (lf 69826975031351) (lf 8781442887394336833544) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 89464347826477860678582280) (lf 117653516173379) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 117111747322053) (lf 9371954890327439704108) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 1130537656418992142) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 8707745986390446866446) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p35066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf94323851108414b9639a8780a5c70b8c1a052e182b6003400c84f901fd4b7e118822506d94b762ef855ca5b7219443852d987b60d0296bc7d90f294b564488830a59f21dc967866aa5a715f424e45258466126405445218a4a14842c652d1a59a19c2967c89111594b3643788a8a59708f40de52c98da218043b3525787c6186c26e83fa8a7b0fb423292568a7714ec2bd853ca3eb01cc8fa52c7899614e2962c73b0c5e1822961c4df07f54b0631784f724b1217e1f5885ea57f00fc0ad9284a57b0bc495852bb87b6060a18fc6470a2e108218ec31d06b20c7a95cc037251d4ade3118680a483063c92052b183224ac295ac011001a047a959c00d02414ac631f805b037d10b61f6842ca55f11cc04342e180da10c216ec2e106a20b728ebc07323ad4ab6293842c97970dd41b783711795049e01b8081002e02a2091c1270032048a955c197008206b2954c33718b54a9e05b80b915711dc606b80fc8ed71dc42f9876aa54b1e7c2cd923711bf1a9c11088df107722fc41d52a38c7a19c2278c4f10b194a8604580a4a53f1cec3b4529d8e7618bc3b4529b876a0c5a94cc0d702414a5e25984c1097634528cdc2470f42466a94ac73b25114a4e07c82daa523022c060528f811602a23ccc7a50f461f9a3cac7950bf61e620e9c65d03a51fce1d787f2a51b022c062485191e20d344308850a5170bdc475884791a2211a944c6550f8e1e4a943c7930f220c5429b52858116029a941c1510296029a940c4cd0e8d49fe43888c391aa230a93ec08b018549ee0cd8209004d49e617381bea4ef006c30452758c96107e1f2841ea4e7095414c527187ca017c21048c79176231a937c2a106d949b616f8342a4d7011c07f52698332196430452678cb201940e752658f961c0a931c66f037a498638288a890f721bc43d521d8032487292fc45d088636ea92ec20704c1496e2588cf49c473b2c1588e2291032344440525987d611bc92bc03d0825495630487a70e821632929c64d0cf949461a6885511ce212246cc39b078d1fe646c87f9112a1752927c5930f590fe61f183f8a49b0f9420d486f91a621ba925c2e716b5068e0c781a28f5f1e7c3d7524980c6020a923c2610e014916326867a8e7b1e9c39e524387c6184422783f88e7b1cf42c652418562184c01881a4a47f18442298670815f035c07f40ab8156003c0575235a46a175291ec149074604240b5523b82920e9c05d816ca42b0e6c90a52398ebe1d64304523786fe1a9c3d95235879648ce44c889b10b91fce103828d04cd041628d87fb103904060808011020902260cb803b0c620b440d940878112003404347f1808e103a005c00b0fe61fc2918c691090d10d60388434a45f2394449480b91a2202a21ac3ed0a66196c21a522d877a1f32915c625081948a638986390ce5489e30981a2a44b066418381d089fb13bc27e858ca447066432981cea443024412b80c0a43f188c33e521d803e030a279c4eb09e61632902c0070002481290dc2a906d948661508318a42f011c081521586ea0f2a3e6c7a50f99484e1f581970092009a908c4cb0b1923269078670916b234c45a47f58fea23226fdcdfd1bf61632907c8251155483631980490821482e448886a904b2354412520982de031a903c2ad067947ee3289200905305bc8fd47f78fee20a2127c24f04960db2902c6110ce2474c1fd488b9176222a901c093018510be1f6842ea4030fb421851ff8cae197c13151f587da47d28f6d1d11bc120668f68818a3fb1b5c13347ad8f3e1eb28fdc0c3003e047a8fcc68b0df947de3d281d30cb219743e651f58cbe10c28f9c65d03a147c606d811ea3df035c08f51ed91ce224a8f5c0f701e2009a8f4c20704cd479e2d48504a3cb196c8f1c3ed086947861f6865f0869477e0cc865f03a547760be8b00a3b7132c28548b3919a22ca8ecc73b0ecd219646a8864a3af197c0e8488591ce2212444c80f112920e646d8838910f226c44447fb8ff6221a413c86b1122209a8eac84311a220428e9c86511aa22aa8e8c14d02a2030a8c2c5ed230a22ba8e7c84311a223728e6c6550df9472e10382628d0b17bc3c946838d0617bc34251c98bf6180437e51c78bde17c437e51c5879e23828e1c6550f2546a61be91a8a383239446b47bf8f42170436c87bea37f0c848dec36104d546ee0cd819d06d920063d086d9100146e6241858ca36f1e8c1c886cd0f7146763cf919ca36b01a406151b3a33e0f228d8c857101f236c40751afa33e0f1a8d6c3ef07e216328d5c6a1044146a62cf86a10f65469e15091a2a34b02dc2e19190a347081c1c4836ca343051c2cf8156a33f464c42b519d8b3e1ec242fc62f082520ae411870591a620aa381c7030bf21c12064c0b72315031e063801701911ffe3ff885e913f1e842e087c28fdf1fbc44f85eca33723b43e15199848e23b6476883f917e20fa41ec8e71079465e06b8026a32b132c283519391b623628c5c7a1231546460a4828b073a0f2c0b6918f90aa46364738818a317170c0a486d907561f0c0b6918991de208644d882091cb239c4725187871208da8c2c8d3113d20061cf85c10f860f2c3fec8e511ce21521e7c7fd10290f3640788db10010d161e783450799460e240849ca2ff45fc69684a71aa146061968399079945fe25784b71a3145f634b83670b19) (ReplayFast.packedGroup 6 0x19c21753b18ba205e29d7ce591cb616328dfc3b5237d4eb617282e720ad498693093a2a7574e8c3088033115621941fd53a9a31a05aa9d3c63d083d4e9602b823b0c7e06f29d1c6110cdd4e8632b8432a72748c49bcd2d524e94d26325823b25db4bb491853338c1e19d2992c7250d054c769cf864b04764bb28e4d1c924c53f5e250849f1fad4bb643c883303794bae975909f03ba4242975c1e503ee421a962c253258719640e752a58cbe10ca943c65525d948de8d69378a44f197494351f7807e4e4a389c63f0e2546ae306931ca353190c975517d8c864cca473c37f254920a6034882891b706648fb48d18f5245f2467c37f2355233603080808cff193433f48a18c42228245fc3eb258922ee02f9324863f0f9418f48a780be4d22452c18f244d226e3cf923682af051c0ab4169829205a20b6c14902d91ed63cf87b4834b063c0d24159828e05620aac14702a90fd61f183f487ef0f8c1fb43fd87c60ff20b5c14902d507060c881c088430f9421041bd832206f20ddc19103751f163d087c48f831e843e048998f3e46a23d8c79f0f6110761f2841c88470f9421147b38f3e1eca3e1c7a10f85218622992c2902f218440b48919136226243bc89110ed20d645f8834900722fc401484391a2210a426c8db1099212e46d884a8adf239c2b7484591ce2112451c8bb119d21f6466887c8bdb229c2f6488f914a17b2446c8a30bd915be446856e909b223c2b7434d909a0d32425c84b06994b263db862925914e7e325805f0942107a9a5c65708594bde02c934aa503018c99c527580be4bda170c3ed05c149063d39280a463017c93a43ef87de48c291dc5c3247548ae0f892408fe30fac3f8522587d648aa910c06f24491d1e035922081c3053c07046978f4e1d1a109c19b0425073e0cc81ce839b06640e6448787de121a0d9c197036506be0cb81ae8363065c0d841cb8332072a207c3eb081d10561f5841489af1ea434b443387da10ca155c19d05550fc61f884d6835b065c0d64179829a05e23dcc7a30f7146761c0919c88230fac208440d87d6103218ac06f06294d8e32d9362a5eb01bc97a532980d64ca28efc07323bd48361f5920ca36f16bc8db539d80b2017c7e3539b86c20d6c18c441b8c7a0f94968841aa47f132c29a51f388a648fa0dfc63f032247cc0df53998e1619aa9cbc65b24014e560339200a58700cc961539382b603f400f80a4a72311a4043471383c21c4a9c7c65724014c86040803d08e9499e3159320a34f10dc043484f80c6020240ac3b5234d096e40a834d1136213a0e8c0650332499c32c825904b607429c6c06501014e2e1568102a71300f4040538782de0302429c065261120ce4298832a63b07dc98e533583ca4cd29c2c3bb03114e0e01c924883a3074417e836ca7030f7c0c4537380c2020a931c65526e51c4e0c8823d0e26498a9bfd2610cdd4df601e846f24914dee0928011010148fe019923f23a64b0a8f9d2610ce10c560cc831523e54b36966866ea613066498452dd8a524b72956c65b255921fe44a88db10fd4b0e1f1861125854dbe1f2936ea6f31cf42c680dd09ad13fe0ad83e1031513c627f84f0a68b18a49a243fb87c60fea9bbc191037d4cd60c8863f26694dd61c6836ca5d706449a5824325d54dce3e3879083a701bc0cc831503a54dc62f1866ea3af06648eb536f8a261082965c1912595156e27c855aa6db0f7c1a151d7860e475a9b5c06d23c54da630886390e2619ba984c65d26114d9e34587c70df94d961ff8558a3c301cc8f0531d8e3219ba298c53126394d8e1f680710a6610ca9b0c5a90a0d19fe393867e91ab0f0c0c148b191aa22c29afc61b09c61d5a45cc8cd11714bc631292f0a6bb05bc090535b807a020a978c4f925e12126473884906994d661ed829aa6af0b8c9aac3df06814d4e1c482dea6a3028c07f430183220b8c1808339038208e414a534f8e761e429a6c0ff07fe029a9a5c643094a107a9a4c2e525ed4d1e01c8082a68b1edc367443187da19442358430a68706648eb450d89f6157a284c5090ae61432997c05f265d104e1f58412a68300e4040533f8c464cf6327867ca6770d841305339806e020299bc03701054cd617281bea6430fac0219320a6671294376533186160d02112c3db044a056c0c1834306820edc15fc2cb057e0db2997d2e725aa19260c88648a65b1a1c355430582b6029a180c301060a4b7a995c15b03054ca61289222a64f17f42ff8026a64b0f94178831f25ee4b5696a8876a64705bc93e53218932104298fc49709221632985c62526154c76296858c91a708e4062431382b600fc053430f861e0c4c1b648a18e5a19f2435c8d5114217b23fac7f510d5232e46988caa637194423193198c4a1a0298bc8770dda224445e53158e621a0a112c03f02b6023411280a4a627056c07f531187c20622987c6210cf949e60c880510c93192493c530d847a1bb2985c4630cf54c2618481d0a60f0f8c01783faa60b1c7c3268700a603188498052f187d64bc2981c6210ca64c06395867ca5ff203c40d52fd841e0db297dc02f24ad4bc602392f0a5f3194c398867ca5ef064432581bea5eb194c91252f383320742978c46d08254bbe11c80caa5db1f1c325819107ca4a243ca86010a1e1bfc210823925d721dc96a81bca5d3056c01f80aea5cf)) (q (ReplayFast.packedGroup 6 0x14543c04fcf860e048a7e6d2cf083d3eee28084149f6b1a4c453c08d0425186e865904c860b21848e9866a8017021c21b800b060a3f1c7e493ed1f9e4e7432592811f76186c7e8847308de3f4c7e681e10e3a4e8c454870510de4f5c958461b860a002c7e492811f763f1c04393ed1f9e192c9ce84370a26108443c88330c363f2c5d4827726ae070230dc1dd114d0c160058fd5019e021c7ec847108e610dc7da939f10e221940059281213a4264823812f026a00dc99c9017212e005c00c815b060a03f407f848905a61364852861b07e93f660678087086e3ed49cf886f115221e4419887110ca192c02c84170016427c9409349266a425c01b9339002e3f6484f8417086e150423a854127ee428424c830526e13f6684e846f213218449fb866b21421c2438890a30d16177c1ef8fd90686062c2ac80f9202d3f6e2e981889fb300cc1fc83fb0912138c9a290a49fab033c8434fb580164fb4067909a905f471c92947238c9a188438f867c87ef144c8224301876e062206ac48b2485002e043800b08e603546ec8ddb1fa24a047dd812f1f6a04d41128fca81ab021c005847301aa392c726908f2502411409a812f2112089480a40d5810e002c239843701aa4e7c438886506020fdc01b93392502005c00c904f27be1c8c0ad80ff014a1364119882f07e91c8e80f872300661cb41fc882f8c2e433a391d01f203200cc1ed83f90536185c94343f7810e10dc180939f10e22194250928107ee00e404080170032056c07f80a7014a1364244823307ea185c82a905287ef021c21b939f10e2219418084a125024154805803309be0fdc244848b024e08cc8294301810e10dc9cf8875111611c423990bb006e4ce494080192096144c180854f2036136498943018ba613fc80d40d5810e002c23584732186396c72c9281209a4f2c855812f044a4072005c087086e4fb4417800b1bb2376c7e38fd31fa23f3c9e8846f273a3f34308928101aa3eec454870510de4cd418f8fcb1fb60f6c1a08301068514961dc836c81ab4fdc33592a31faa1c240f2823326b23f2a059c8150681002e41793ed010e10dc29284751fb20f942508059211606449e8939f10e221e443288330e4642f401b92812672414400b80192046434c11980a502b6408401980d5001602cc0e082e305ca4b6485750238916185c1fa83f909b200cc98990208e47128402c908b273e21bc4548879106621cc45c887110ca4f449fb9281269a42a41ed87230c2219ac38484bb0536490c11980332046177c27f4723a17e08cc14d82950e121c8c11c866b2182178c8be508ba122422c31e8611083e21bc45493f70cd6424c38482332171431e2e98184a1534fdc85490b10c2208cc335870921730f8414d4fd9886e431484690b90c7e015c7ec861121560f6c86388a925c61c140e0823904860a6439490c88a4b10dc01e846f211e433486193d1273e21bc04088a9002e4fdc29290cea69b015c7ec93352095485e1ee87290531431e9fb866b218e1c2411993589fb318440f2867111524a049f8482fa7da021c21b854108ea00f44178fc71fa63f3c9e8939d109e3eec289842110f221bc41988a9266a4fdc7e58fd5010200649a68fd7096612ac391866b1a3e183c1ff812f1fb23ed41699216a69b3f3c82ac5131a8920be04393ed0a8211d421b882f2122423425080590c7a107c43788a927ee424c1198499024d20be04393ed0a8211d401e93d1105e4d3404080170032018c828812f20aa40829a6c03d010e020400b801900c610dc9f4934d025e4fec9cf851310ea21bc44588a90a9e13649fb931327d54fee82a901ca69b41349a6939f27f3183438b92cea7d30f6c2e984c103164fa49cf886f115219ac306934d025e056c9f5c52520454fa6826815b27d14d362929052a0ab056c9a6482fa7da021c2a08475007a20bc857808100c64faa417c08727da150423a803d086e0204031882f094242ac82a904c905f021c9f6854108ea00f40408063002e4f4421b882f21564e7c43788a90a4a42c49fbc60d0e2e19aa9fac62b082920be9e8843703ca415441753f380c64a629f8c0570e0a21bc99a939f20994fbe32b91e2a7db019c99c53eb826a414298ec05726394fa6097901ca7cf0f7c0c55261a74a1c7493053e582b604029d6c3612535415602a9335106221dc9cf93ca905f20bc21b904d273e21bc45484a127264eb4171805720a241542f052d18c7a107c30892d0a7c7184433853e18b4612729efc489091602a4943c233219d41563849286a033415480c812f2159406e80d812f21754f7607980e0a7b7183c3384c8b8c360fea57dcae515f604246454ae5821a042c57253d9a6ee4b5421053d7821a10829a4d04d09424d229b8d09d025e405a82ac12d026a407a417d051208a415402b82430e2206f44178705117222a49b886eca7ab00f49e9c62508214f4631f864b21894f3e3278680a79b21dc0858422a79704d486153c980ce020a868c51721a1415e827851120ad4d268228057209a414482381e126914f1e1729392a78b0a8c07053c3985e043c60653c180ca02129dfc64f269d4ef615380e0a5d74bac857908903c2425a9ddc06525894ee6250851319e1432e2898515219519d643e88668ce70a0440045e18cea178433953b7915219aa0dfc60f037d4ed6280885ea767) (q (ReplayFast.packedGroup 6 0x4e48b98529281500aea1b804d2012415c88380551f663c6c78c81bf22ee189c9ec904300564bbc12f8693210a508415e82d1059245ec93081b10252322c8b083eb24f60db40bb8303023d04a602a8fb30c960144a03900910c61c14437927508420b8c28793c70251498602a8fb30056501c804800f009249848b05421837e45dc9ffc627008206ca930d26119151a4e02a8fb327b24ffa12fd2ef00aa3ecc9ec9043037e45dc313804d0c9a4024a1b81971e363c6400881b3057a0b44164940b004a007c06e86970c121a4c1b6825f02ee032a977c0551f664f6497790429917138c64553d9837e45dc02694372012415c88380452836508406b864b00aa3ecc0289407201205bc9ae91ef0a1e0b8c9ec41bfa86e01547d9804d2012415c8838051280e50e48a89421026e410ca12816f23de45ec17181bea87340249b682cf20864f1c804927d286f40240349085284250149b6505780d6415aa10d42122a150d64248837044150ce02081b0a863189c9295207a40e0692a17c3f925b74b6c91845238c66148aa16c0452835432630f90c8a5c718cc02492e2a853073c40a92f2a84b011431882d50365508e319804908290fbe04783eea843421402a81311f6540268048055019a3eca991c6010be21db2977c13722a145e616881b28a47012420942258a4614742c6404d844a45dc02a8fb308ba0132027c251251901368bc80551f66012c027804d210a4c8c8045179844a45dc97790d90c2650a4a10916b22f218e4a0380551f661c44066866f201222ac454806d104a1c1445281a5042a0ab48fb9043025604dc9e3908522a24a448eb94228ee300fc0ad92e90ee21364156936f07f54bbe02a8fb325de5094821942122d601b493e93c780aa3ecc09593c6a84b0104a12542b848642f2a14c0551f6600a4016802b21b250948215427827a4542a12c0551f66033406890092256056c11692a0a8435084021916122f2501c112917700aa3ecc02986112599508e11c90bd220d508602a8fb300a645e41129177280e4b34305861301a24364989912aa59b18e4388849f2599089602a8fb3044a0344895541f80924d229dac04727694b2e32292caa83b056c950541b8c4e506616781b2a81b0acca06541780e247eaa0ac61f07f1503630e81a4a813120426b538785420c6a17fc069270d089602a8fb3044a0bfc883932925dd0bfe02a8fb305fe4bbe066900885ff01547d99151280e022c17f940925de45ac233940ca78f05bc84252efa2f2191402a8fb300a2501c24f841f278e21e4842883302de01a497781bca8135024a09c16f282301a493e52ed84724bb2a04c1b522a2421418e940185ca2d6a17fc0551f661114a04916a844b0f6c02a8fb328023c6c78c80cd2012022c112908502de01a41a0834301820c0c17f91a2a81f4544a06c13d22e5502e0959084a81301547d9931b08a24582a03c05500f23ecaa02c0551f6604c40959151059e410aa01c65f039d089602a8fb31e363c64095822520855006398829aa7ff04ac82153fd8e3a110c33753fb88724c72966d2cd083d4fc61fc91d30cdd234e030808b11a54fae239803b24914fa60329346a7bf18c40d953d7806a10f40d2920f25454f4603290bea79717bc900539d8bde06c29c5c62703614dc641288ab0cdd4dbe43687f703494d66158915080ab4a1c8048055019e44aa9abc513088210829a6c03b01054d26329862725c74bcc0e781b3102a06c2939c6330365015602a9023220d232631981b0860b18441824055a5c645cc8d3805520864a1c80488c922ee4d24031927322c200cc26f808708d645ac9cf887110ca0fec305861f21b200ec9895349a6924212218c06708614d2602a904325c604bc8b948c9a5c645cc02a90431192076c86c803b109e04bc84248c98c7e4b8c8b991a7250e402402a90431192436401d91f322c218cc989c22d0361232631f80570062184c464922b114a454410a931311521c140de8239268b0f6c14a53138cde1c249ac48c98c7e2322971d1a7250e402402a9043010e11bc234847322c245ac8bb8033273e21c44328825248612240938215045a43640ed88a4a5b300ec0d651a980ce47ea02ad1a922d6019c02a917308d24d1a8d4c039271a441c043805522e611cc8bb92872012016431e84370942107c43c883300724d040319085266a45448d481db21b208b416781aca353016431e841f10f220cc0de91a90472485c8bc405580720154427908480ab01549f6916a80ab00e49c691070c964b640438437209621e441983db250e402402a92e3038208e412182990e5245e296cc13522a14b0e03090bea50f00dc4665273807a11c4042526191a6218a868c0350c2619bc4558865104a0fe40d18489042a4ae2867d12b04aa4a32865c3e124e5432601a83fb034a13649c550c18c7e498285fc03b010142f631f81e7037942ee3e391c8a153192c02f823d093e4bb2469c64b00be1c1446981bca1171b14399505784ba4b0a82ad0570a264342829c02702220302826c63d115622a4432886f248612ac20f504b80ba4dba434c73524ae1e044518868a08b144c824400b8016408e0329338845708ac347c68f114d408638e87112145407e15082d6a03b11d480dc03d2719406632e81cea02b056c16e500b855249027ecc20f0c113f568e985e09fa3) (ReplayFast.packedGroup 6 0x39942c3847108de3c2477f8f13297601940318e891c7e14dc0ed8513172d3c4e21b80c11bee3ab477784a100b220ac4af84711e1218f420f88791066535c732814d0332249c74480b503b606f276dd4d706ce0d54a6e4ead92be010c415846500ce4c9c9004dc5829e05440cc8073004d257e2bc858b093a052c0a8882b006e029a415cdc529b20306a6b8e650b1615e40a8814d29be3ab4a6d821525da01b44af80c11db6127411c825504a200d430f92831e263a2401b86451b8a0764028882b03454bb6a6b8e6523a201846e2806b1d120764a6f8ead029a4bb412a80c6a5db3bbc325805f23a201846e28445029a3c4c24f92ed018d257e02183eb29be3ab4a6d94d71cca053c0a8814d00da0304013932704aa09441478f131d124c2c78481db0e22257aa6fd4d706ce0d5413694dd846e536e2c5814b0af2054405580a500861272a6bc58b029e15e40a8804129ae536c6fb94dd019e3ab2a6ec04102960544a6e54db8082052c0a894db1d5a537611680a4a9b701840688dc4a9b303346fb54d7a426127494154d5a2f206cc1678506a9a717140b640cb80da032aa68c60d03ce19baa67c06123a153362cf83810f65532e087877f1c8d53268c783c8a98f37cc2218deaa98b128c2508ef2a80701cca0154c38b1616042bc85871bf6127c6f554c1829605340c154bf84762c92a5ec4a5185d3b5e0a5814d2979303e0978e0895d339c4715835d06c6053474b831705ca2ba405a8c0e9da73b4ca5f843d08a63b9a769cecf1dae111c76954bf9dd610ec77d54bd87be060aa4cc03b29314c163459304a977053c0a883eb007a009aa59c36706ba52caa5cc2b3164d4d9e38f9366a48b188438f9244830f052c0a68186a96f07d476154b5a64e19eaa59c263019552c63279482a95f052c0a68184a95b194c33e482b905606f2a55c64d0df952a66dc843d1b69529e22e844f1b6952960298420a9471a2c93454a18c7619c2993c14f02a24c9a385c70b0cd9527e222845b1dcd527643b88bca8d716eca35549b847a37ea065c151029a032aa4cc14f02a206c40cb85f5004d525e1ce83c8a92b52540ea81eb1b51525672581df1b494dc60f6937111494b8e32f807325c5524e35886bd0c11524631586290a05523e3d486910b1952360cd819904c1522e2ca9172a913100c23f54878226046401354858d8216bc265855307fe51c428191832471520e29d853f0996157aa40c4cb0aa61412a3fc20d04cd51f63ad87610c1151de10180b928ed51ee2fd85ef0ed951e623f84770ca2478aa3bc27307521b9c8cd54758b2a51a2a39c59528d222242ea54718cee109423a546f8c5e027c209546d8b0615f429c546b82da206640c85d4a8d30df40ac546787620efc3f55465887211447c2546386e209c4a3150d39eba434c0f3909284d301b429f426584d20d6c132546384060882a30d39b04c5517e3fe87c0a8bb067c10e545b8cba0732a2cc4d301c150fe03581ca91bb50fc46e5457875617143e15455a2221edc88a54538c5a06c29a2c0e3268951462cd87b2a89f070c19f51fd816247f2a26c841048d512e31681ae908320844205449835e18c431687b8a88f080c13a82208f6b1a9c2cd87b49137166c44d54458b2e1ec2a21c5c90f99510634c87b8a87f2204273543d83864a6aa1dc7850f1650e635f86b30c1150de1cf87c0a6eb17049ba542f86f61d443d84887910e146aa13c6530cf5508636d87c2a8370a8416d51afa35e1ec2a07d19f0f6545ae1bd916b0f61502e3178410a80f19640e654058dee0ef4131806b04cd4f6647287c2a78f07648704883902e220a9bac6d90f854d761c0859f0d321eca9acc4cb0a6d4d163a482daa66b038c16e52ef80d6009a958c3ab0f8249868c4816ca39f19543c851978cb610b28bdc6e70f8545de3bf8d7aa2e703940ab516ba39e0aea8b0c361046d45461ad8236a2570ebc13344ed89da1632883c77f0f812026404813e910f221c4774809901e202202ac04500a9436608387730635433e31381ae835b06bc0d685ef001a073a842c071085d410e401881ea01307a43494fb38c4e3c6e01d81b09e33188c0df4693806a5034413925687df01a48cb434d8c9606f212fc76d0ece0a849ba412980d24d7202ac0d901f9013631f8051217a4ddc14f83a1048e20fc1a6402b80564024036804d00aa3ecc06890ce805701547d9802b21b200b40269009280e097c09488230346069410a82ad01a244ac8fb825520864d149ac4129825245ac026900920ae441c437864b00aa3ecc02894070e0a06f411c927508424824086908484bf00ac86c861322ee013430581bf8c9a1c9433e4177896612eca174129a012013421b8165025245aa0b2c06d271d04a602a84451f6500ae02680551f6650dc0158437271e11148b5402ba86e01547d9804d2012415c8838051280e00ac8b58657271e478c0949043284a45ec0bb91770c1e06fc23085290aa64584842816510c61c14958933505c64544a02833e82cb01547d9802f0a5242140268f1b1e320fe424483ef026208948a88165059e04020dfc129208650948bd80551f6601348049057220e00ac8b59437271e05dc8bb860f0c7e0114a0391730ce222ac43292fb22c218cc0d982cf284d05de02280551f66119ca0d940e825350dc015916b009a195c8f180551f66)))) (q (q (ReplayFast.packedGroup 6 0x531a56ac831114210dc56a8e2708de00dc72e8ea91dd639848e880cf1be5398603280611d0a4c746f94e5d9cba386c0604e5d886e22840608367029616041ae858702a20294053821509121ae47068e5d0096019403080631cca0984744853f0016184c4138de79d9e39e498e8de69cbb052c0a880a70912029410a8e5d0c22209c8e88dd89cbb47447154827806a209a706ce4f1d3a00d47064e279062030471384789c23322c15b936e95ab2b5441880c108f2010c72c4ad5818200dc72c483181821cac056883108e611b46d688a115aa3974326930f01812b560608621295920c606086211cc2509c060924515aa00340a5815110620854052483181822b5400688a1015a188473088310096384493380611ccb228473480c10296054405282351cc939a62c585810af2161c7468edf1de64fec6fd4e659bb238ac6f788230e0a4b2c0678ddc9c57033c6f34dd9819e3762708c0ad114203049338e5c9bdf00d430f81a295ab228405680c10c423984418926715aa00dc72e4ad58182398431094b490630d9c1ae82631b5a3a847388e11106200dca5a48319d42017c758814d00c2018c6f08def1c5612941218831279a2b52730c72b018139766dc8dc91b6a36a421c90a89cb3052c0a880a51ca71b140534e4b80da4742723c36706ba491a70dc14b02a2386a721c06b24f902b606880ac9c77007493b4e118c86192c7464e0d914203040a58151014e02942448215046a393c30f8826815b384471d8ea1088a02b44508e0d0c9e391c9934e0d815a0d9c1ae814d1c9638340668de100d6390c9b380c0904f0fe441381a29c9738ec750844511423834723ceb7019a378403580691ce222ec7154e4384c6031a71dce0d00da03346f04e338d9e02843684e2f801a47ea714c1970082009a056c0ad01a23aa2713c04309324a0a056c0ad1c2300340688e0d819a47b2056c0ad250603040a5815101a2029470688271c2102b606080d10159386e11a80a49c2f03a40d24e11891212649218e9c9c1b22840608215046a229472740ad82960544014802f005a3a747278499046a02b2700ce011c0b19547024e098472381634587c70e421bfa6f7c645259606f41218de0914303044508def1c0a19fc7048ea903e6393a704c1f903d63982702cdef056236b46e0867f03da36926fbcdf703f607e474b4df7a96e3aa26f7cdef0cff010433f4def85624c0ca4a8e711c9e07646d64c0f8f6e2ba61ee87e4944b127c63349a3808a39924cfc0491cc9228606088a100823992496c9a31b8236a40f28db091433b6c1588a25125a36c44cf88a11b8124b61588edb144a24b44508ae8925b0ac476d8a25114224b2512cc0f1b4a36a40eb8db0940328945008dc094331e3419047f58fea4d7a4d1c9a31431303e60781ef03c6392a607ce7503b2394a574cec303e6394a496c1fb125928965128e8503b23982512c1e703e6392a50ccec303ce39d2500cda903b636924d1c1fb03c63a124cfc1f103f63692496cdc103de398233fc62d1c5d0ac69408ed7056200e472382b1125a408c95780870296053c01c80ff1dae15e42c3847108d6140c6fb87230b020d9c1ae82630b0e14dc1b18317029605340c18185018e4b5c0058e371d5a07a433f492d829605341f0818285633c2495782b08cff3a5c0ea8e74856300dc76b814f0b02161c0a88e110cfe11c4235853715d206640328027133e24b403285870af2141476b8e051c7638cc26f82b11c5607a477f8e2685630d541b182b0933f01942c385790a0a3b5c1aa83631c2e3b9c76784df133e0ac67778c0f05ae0ac44d1499f8b1616042bc85871d4207a477f93ae925b05440a780650332009c2c385790a0a3b5c496899f1d4a07a477f8e5c933f386c1aa83631dde4eec9948c0f05ae3c0c6f782b1094a267a496c151029e01940cc8027029a144c50c892d144a4eec9948a01016e530a512c14b02a238241449283014a1b145124e099c1a137c74e4c0f9dde4ca40054ae99c52303c0ee81d7026a3a947778e5c8cff3b5c01b8e110c420d542c083630b0e4f04042806100ce14dc7148ae91c123a046ee8e7d0a26390c777867f05ae392c74682b1094a319a721c6211ce207a47258e2f846a06c2574ce290b02161c29b8ed706c60d7418b836703ba075c72182611d7e38bc6f0851315d1390e310836706ba0534777867f1cb237641358e431cd138a671481dd03ae38ac7778e269d7f3a940ee8e809c5f39f40ee8ea09c2338bc708812f1d7d228632988a09e1300dc76b8e479c8e3b0c7848eef1cc2075c9c68e849e133b5c76190231d5207747424e479dae391c8118f091ce2079474b4f0983ee078473a4e479dae3bbc72381f103b64e3473a4e479ca607949c68e4a9c87090c25293c315a938de2c0836706ba09ac2c385371c7637547148e371c86391c288824329793bfe11a94989ddf00ec7324edb8296053495d4ead8b02041c2c3853f06ba0d9c1308de11d4239c47588eb7298a090c28b8c2e9d1319543804e65845e514a607cc0f1d0138fe01c80fe9bef053c0a582d501f9257e318917890570d9c1aa814b02a2029c0558041046d03064af8043105638fc0428e3f1db6030498a8f08818320ac0328e891c7e03046fb8ead1dde1284a6b8e650886076c5bd4e3f818237dc7568eef09421604415895f29ae) (ReplayFast.packedGroup 6 0x2fc98482630336083c9ab8340a73346c41a253578f4a1e2c3c2818b0e6619e4304895d235a25ec14285b1069627ba946ccd7251a1cbc9ab537f873230429abc721031217441df87cd26ae4cc424a53578d3200a41df85d10f9a1afc9bf83410f164d5a9bfd1cb017e4c229b7c3bd23d14c2e152836ca51b4a34985535f816a05b2981c4050eca18d297dc5f30bde1e5a946c7310e520624981814d0ba20efc3e6933102f24bec94692ed00da0d0423c878d0f164d5c2028558a6174c0c98587330cf219dc9af536786da46ec1058608a6bf06240a685d1077e1f34998817926ae0d028f6c38923d94d5e1c487a505421e141b68209041638ec0624b09961230c405b8ad8a68b2e3c7008a5aa63b01e45d74b09816a02e4584530b86ea4c0c36b930aa62746b493d530fa0ae482419052a7a54e2e62985c38906461e946228d4b04f20e6c05c83c510aa463441e923b048e2c5c100814d077e47b2981c3890f4a0ef437b828f040e472ca028237057a4c248d185810f994bee94692ed00da11f2977c84f09294bb6030928ca5a3010c20a52cd803e0492965c28504f22d12958c7410c114ab60308494a54b17440c4528388fe11d403391e2a4ef01940e552478146062a922c3ff0939490e0488212a45f02dc2e1816ca3db08dc8bcc2bd06d945ce2e883bf0f99441e3ab88c7111d432637d8608a18309e490a50bd8f0a1822826c6a704413f0e10594089f770e648d94f138ffe0f22784c5bf02d93c0e37c940886970dd444d88e711c60d2c3ff83ca9dff0edc1b64ef380824c4a777c58309393bae34f94509dcf0a147674edf8162034a76dc59f28d13b4e44c859f238a51a2767c33706893b0e3a5886a9d7f056c16b4eb787120a3c0d48eb1840e08da756c6f10dea18220bbc4bf02ed3aa621c904c85f710f417d467b888619ea607c72f181d3a9631f94d09d43110c9664e9d8c3e4f5a74bc63d27f93a3622790c09d0b10f49684e0d8c5e3832740c3a92841367631c8d9c904f183ca50461d8c3a209a73ec5c128ed39e62e292b09ceb0de48b94e7180ba4d5a734c051285538a62e28e289c2f0e9470b4dcd87023732027c06b009d399601a9414869b017c1a64e618b2e50ba72ec45525f5322e0198c8a8f6b0dfc3da4e598c4e06ca725c1e12749391e1f692ac863f017418f470f894a1c3c321823f0d0e1bb26d2c62f1b4937161f68dc4919301244644e3788e24f52717c073254938ae1d5918d11ca1714714816b0ee6041c29c4e2987561f02713c3810b3e203c8c98157268a467270dc59701ce0e040ab4e178b7a441a708c37104fe0f12706d46f081938262cc94689c0316740ac4dfb8b7217526f9c06104c937ae2da85950ba90416082816a9bcf0cac1a24de18b7e042c0b54ddd8baa48bc3e04dd9910e1f026eac26304ce022c9774dd18712458416c4dcd8b3e05626e4c5111f8512561df93b0891f123c24a858c9b7318a4a5142fb8c7a1844951802f115622a4432886f07f61514a5242f985f60d2417c4db580a242f26d4c865104a43226d2c0471f75367630693989b33042c0868aee95ab2d2413c8b729347053c0a88e289143149c3ca48318cae1bf2413c2b7034919ee02f92cc86bb1dd443541af801a4802065c0c1005208bc316835506c6268c16d81ae815b4dfc0de4029815a032c6d68029019e3662014c0ad019647440368db9005236f40348da100d636a4325804b1b5a2284060844121524d5c45d8dc910f2374441986551c120d32065c35d029a49f401b80c11c36032c21b9283093238340a8814b014a085424488a11c5619ec6ec435d819610dc01b8029018216042c3806700ca018403185372506386c24c835d0015032e01b80290182052c2c0858702a2029470d9267042a032c993804b00ce019403080630a6e002c1ae8ed30c9a193c7328ead1c6d0d760a8814b014a085494184890182386c4508e0d0cf6379a065c0c1006e499c065835d010519ee30f882686bb00dc94180c102a2052c05286b9042a386c72c80290096019c03280611da6391c7328e0c819700dc94180c102a2052c05286cb0cf500a60149391106100a641883ed015a2284060814b1b5a0d7421b846708c237046da871d0c22032c6e28029007e01046ce8da51c2237343148ad511564da43378dc90c761a2c934873b1ba12b564328825248637bc24482150155032e2308db508ce37046d6871d086e36a431f90c127463664454806d0e0a2b5432b80cb23c608e429481bd00b6368256ac06d29650d761ae80ad0182499c4188ad5294e370256ac6210ca238bc33dce590cf50d76056883101822b546e08e4b1c5e36646d683ed06ce0d746e28da904c208ec9228dc90946307256ac0ad0182499c6da8dad1062228438e8ddd0c2200346f088ab26d219bc6e4863b2742149c6e848319baa02b456a88310182499ca548db50c2236e431e8dad11421c749fe88ab1bba378641288650c2200a401f804107f6367470b8da49bbb22840608e591705375656a933710622b540308de11baa033c6f54dd591422b544188de106ba01941b3806104c216042c58063018215e42c38df31bba375422190a9117638046fd4df395aa20c40678de186ba01941b3806104c205347508de10886128460e80b515f120c64188eeb015a37047548ad511424cdc0308e61019e)) (q (ReplayFast.packedGroup 6 0x47146e654e7901e3732a72c6c5257d538e3d4820b06d90bae0a4918d107a0bac424535f8b8a4d7aa70c8570795537e1c4836d05ae53460d3927aa9872f1476d8a6aa97b0a744245499874e05b2a29d1930f65501605c8cc6a7f7053c15191a29e13167c1c0834b02ad3afe05f9498992f1e3418d498f8122335a3fac73104c91e167f2943f21b51d0694081788de7067c16b451f816a0e9c784434ba38a467217ac83b1025058e0d39284812306240c587e718f213cc3f682f50f0a058c1df85d1029a1e941c5851f22e61bcc1b6834b0bf21e241098017003e0244a02434b8fce0efc3d28c7909e61fb417a878502c6147c37985d122e605341a585f30c021d049e146f3877e17448b988db053a4f5c1ba8bdf0f960f1442a879f188a0a548898e9521b6090442446ef87fe520228fc38b077e05343d2851f1f6a0db228fc6f30dde0dd45ef87cb27ae0f1442a83bf029a1e941c591bb0f3e10dc14e82a50e521f1c3908e95222e212428f898f05861fd4812498fa222425c10b8bfa8feb18c4319911522121cd43fa451fa8ee1824101898e82c7062c1df814d0f4a0e240b182f786da0e241138ebe82c70dd43e585d1077e4f5c14e945322e61dcc1e48855108a0a8c1528361029a1e941c491bb02c6028c04e809702b646b40138c9705ee041c24a806d00c24fec2f785f103521e5c24382dd0b1a22fc28f8476992f327c2558c96a7f70efc0a687a5071246ec2e891ad004e4f5c8b9882900da0184a5e85f90cee1e24243858d07e24fec275847ca97b1f2c1ba83c910ae464c3cb94391c76135c2c185370aa6349c3b384150b360b743d992cb045a122c8845453854a0d841df814d0f4a0e248dd85d10dde1bcc3948721046e06a40b194bca80b04940bc4785a80a1e140c453038a8a35923c2d1730f0a1e2c1dc82a10f4a4c0c0c5834b829a0e2c8dd836d07162f7c5188bfb0696349ca4994210b6212740ad840107fe50ee3b382daa60745cc3c2878b0ba205341dc82a10f4a0e248dd836d0416062c96594c30e9245cc1dc814d0f4a0e248dd82a106da082c1ba8c451462485485e943b10ae19e40d4930323265116a228d64a80b1f1c37983b905420c6418d806f039d13fe07780f5004d0bd627f87ed0fce13cc63c82f503114f5e1968cac90b3463c0b442f5a9be062c37b827f069650148b985d1077a1e941c58d270b624f5c398814d07161dcc6568baf07324604196807910aa216c42c88451006202c17a836d049a05e40838435028604fc2a080e308ea232416b42f59dbe0bd29ebc3bd029a1e948dd87a50ba205348d686f722e632b46a5832d2226127c251910b1fca196c9eb80bf23c612043c1860928a65342a6fcbfb280b0a3c37b9173029a0ef43d282072396501432e942889ff1fb43f384f309fe31e2a6cd1b1079549162d49244a9af463c1e5536f81ea06ac16b44ff831213fc9b754d18cf21cca27fc27f0696349c37b91730f161e14a298baf14621e341508337068a215c4078edb15560e2c998867908021ccc94184ff0ab21d9416d536fa6de2fea949c74907164a4a9b7c2a10dee0ef43d2828f040e468c9b7940523a1531e8c7816c8f5f1a643d754c589c64eaaa61c38905b20b6c0d4815f297b46b430454bb81f2062a46dc1d311b652de0358494984f325c61394b3171d4d4601f9350a96b08041b654b3836e0cac86d54a99b062fec7698aaaa94f0d841a983671fb152961b0835305b1526605e80268feb1fd4645549585b20b6c02281b0a8ef25e44bd86089513166c2cf8a88a8df0c54135544d8546009a946c389234646ec152860889e713cc66b504d8b520ffc77785029be748ec1d3944c85d7091417581688f9301946f944f38fce31e43f6928d09e61cbc3e48bdf0d320dd4191904d0d621af4390834510ae464c3d9858f03161a64014818907161e942e883bf22e646b48dd90bd06811d061c585b1237646b430482a50e820db4a10858ca09b1f245ef837506460d1442b883920991f269e1872f0f91514e5168a312925514633f82de8f931bdc35e87c903154a963a482dea17b1e2c85e47c98d3216c401487a506824a943e491ad26614a96952922ca85f4a0c006803d23c611f2a15c28504fe2ccaa13c263274a099a998c38b02960a849e644f38fce31e43f6928d09e64cc414a54218902120c109541588f24d9423e53fd877e06229fdd48108f2196c3cb53318dee4cc41a053d78f4a48b42c6865b0e8214b43cb53d5841a09aa998c18b05420ef43d29330a79b0ef43d2878b0f0a3f62998c14b07160db412681890ba205e4998922ca763010c23f4fd9a3763f641b642f5853a0d8417a81b504d54e8664f80b715d513ce3f38c790fda4a349d084f2a09b31145fd8d27040641325efc27904fe2f12279c4f317be0d029abc04127152f7e3d282a107723b5c0c4818b0ba20e2c3e691bb06da1e341858785092a02449ab80c50d2a00645ef85b10b1a12741ff83f097bf4b2c9d88bdf09562f9a279c4f306814dfe02092a0a61f327c05c8c108f970e6c9bf44f38de61bbc3d282a107721c943e387cb03123b5c0c5930f071612541b681170236084c8f1800f012a020423e847909e615629e1cbfb04fe4ec61a58d26a7431f9c63c87ed251a4e840c441ff836a07fa9d2c06b25e54e8637b83bd029a1744916933102f2) (q (ReplayFast.packedGroup 6 0x5c1c481a9046e1b2c0534a5b95822d8452d8b99074648bca73881a9263081c13091cb0f764d143f1892f12622b04392953b299e24b29a2c3ab2a8925761ef8249040e0a34130816f12ba4ab6150831692bb0924146820704c202fc99c816f02f605348e58d89261e28dca96895d255a1f1c19780791f223d141788f6492bb1e94103838912ba296ca88934503521b2c11b4a378fc628dc51a953aa61f081c1c487bb0fc61c8411b8197146254ea956cc9f096632aa61dc063255909260488cd707be09225d2c3810b3e53aa476d4e5046d08a6114836c849323b40488ba51876408c9878189054230545b78277036a5014035806f092a0c6c6638cdb0ee60ea412454058542272c4e681cf0cba553418d530f982a2dbc13b81cd287e194ca029574987702445d28c3b190a0624150831713962734aa74c3b81222e9460a88ed16de06dc13b9566974b4c3c1c488ed174a408c0c2814b1fde0a84a718c3b0ca655740e78e3b0f4e0bda61dcba511da4c3c61d8c44a54f537c6d981f71b8530ee0c290231fde0a8461d806b00de0c6cab982772af530ee0c2838920463fbc150814b039e197418d8c3b04ee537c1b687472af530ee0838185029606d49538ac1074e05a440f8821107e23bc063945b18761f5ca938bb2a8b7378ca5a82449fdf06d40e6945b039650fc329806f1fde2d146088ad900f20cbc0848f449fdf558c7f79577016a55ac57555818cfa55761c4955caaf72c24abacf272aea3f92a6fcdaf1d3607ec7554fef96c24a9c7de878505d23fba5d2cc4511da4c3c1c48ba505420534a6f8653039e01ac037849502f20c6c2bf85cf06da4efc11382d8a9bf23b49879023174a0a84a6f831b0cba073c0358baf04ee01e4ab48f26a9bf23b4987902307122e94150814d00de05bc08881cf0bf617f42f78baf04ee55eca6f836d24f6069c07d957f8ece0b62abdcdaf1d36378c75580b903f62e7261dc27b04ee2eb25d2c1b528b649dc0e5943f11b601bc0bc85cf174a2d146088c49187601e4197877f1f212e965d295692af555f603c8f74aaf73c9c7de81310f0955e603c86db1efd55de79387852aeb07ec7f5557180c6047aab4c0b91a954c3e622930f05420c5c3e28319071223b4ab481852ae609dc17b95711d3555ce1c482a10ee64a9c5608e7917661e9417b55719ce6078c6d7556985420c5c0a68111022e1f145d7827705420e24ab48f751d36436c0ec836d044e425aab4c2a129a30e2451880791ec636bc0eb836d29a23d4a987c8ed261e55a2ab7d2530cfa55b632787ccaad355a4ab18c44aad355a45a28c112ad701e41978f74aad332b4ab48baeaacb0e2416e82db034e5132987c8ed1b124c3c99c806300c255945a28c1115b20cbc0848fbf019e417aab2d563161232b47f28fbd05ca3f72ab1c277175d4c3e0bd933900c60184033849502f2173c9878c11189230ec5358e1729ce23a2987c087086e2e94ab2930f0f2a558aab2cba5010e11ccab2930fa61e02e45cc9569836e559e19790daaacb3f947de81351fd12e9613b8b6117662e645d2810d0efe02e43ca8fc4aac73f747f28feb1fce3ef47f781e5117555861d09552aabf3c8c79481f11e5955760d4862305b1556e3278792aaab5554608555987e216321e6cdcd079a034aaabc1b72aa9043e2df83ab1c2e043ca7a555599562bac6589549874e54daa90c6e71a9153b636e8d4e90130e0440491a0a68b0e040a99345238a53b2476c3e12a911f161c480632a420202124c6e70b82092447687c4aaa7331caa8c24911da45eaaa7c1172a9b0444aa6818aaa43069ca90554daa96025c013554b8712069c07a82d6aa93024466b484780c6049217cc84705f1551e40a93fb02a200a40138699014220aaaa2c20704c2472c05886d72a6a534a6e8c1a91ba14dee031937aaa870714131553d85423dd474d953d062e0c6c0329018aa7b0a840a68117022254f2aa0c26704c21964a9fc06525e554ee75b86f10dea54ec756553da682537aa9dc7a7251954e600b80a68ee300d43b855378db64d7ca9ad18928ad02461e18090aa230ef4a88553380f22e62a98c5bd1d0154be95a884e9d6f1afc75b552d87761bdca84942684931b9c12440919b120ab4048952b9a0e12b46a555298b8a48f29dbc7770efa1fbc9db5527a2f62e625c0c07900f62e02124c0b9049154961cc832d07914a9607192a4aa4704343bf82f8aa4300e416b551f8546035c16b551d86ea1ec2a8dc78d0f99546619b8baeaa2f21541a242f782960bdaa20ca650d5f39f454646ad838a4a6a065c5792882032a2f1c6af0bc61ab2a8ac5c10f811bce379821caa2719543cd522d8df648b2a88c6fb0df24a32a6cc37304f20e6c2cc94d902ad53862598d4ca8c7518c1b8883929c1543e2558d488ad7463405a82eb0ad605b2a86d4d91c01147e6228b170a3e35daa85c38d077a0d841529509284e1be4304947d0d8e1ee2a84c3bd0df6098c32e9172a80f0ef42e891ad0c123afc37d826a9ac72fe47048d6291b70efc2e8940711b645caa83c7b705b954166c595038f9e3622a80c6c5046d53fe1b98e00a9fb327c8bdc5c122f553ee1ce922ea9f33c4c47854f79c5253d68c4816aa1b338a486c816aa9e7203c13f94e0a9e3067c16e54ef833a5132a76cbad1dd62e3a8fed45723fa534aa75c7b329d3) (ReplayFast.packedGroup 6 0x24b455484b3151924b646f892d29c236127a7c5a9093924b64968bff81222fea46fc7d711bd24b63a4834a91bf24b45ff8aaf012251023dac37f11be1ed2700c5cf023605e25ffc92d17fe1d241a58d8d1cfa35326f9c65b0f252ffe0488bfd17fe0ea40488749233a235c472917b17cd336e1d083a91961311e36e8df2879f0f3c4774acd97fe2b34aa48bf8984f09ec1398bf886970d2c76d4b1b85ea0872496c749012224b2560c1f121c124b66238a6b0696530a2dfc3a707522c6a160d24306d90af67b28f5103e23daa114c5850aee1412105c64d2ad907f68d883c8820b16fc08241b78b3207f2059d339006e54e2048c1b7057a02443d194af0166024415e818b0b660624a5781b70f460e2410582990d861ee41a082c1076e4b7a105c091057a062c2d98189295e06dc3d1838904161b2436186b706820a841db836d237608a43db87eb05be174407a80ef235a304485e927b296e0c8212fc92d213e4f1c7be420b857a1d1c048825f031616cc0c494af036e1e8c1c487b90eb61d8416882c1013a0d0411b83b70336082c6088ac10fd617448d690bd064249a48b94ac18f560c8c1a2885511ca2b02496c92d03ce07cc8434c1182e6045c088931295833114a82839b158123b633b873284bf0af466b42238b320dcc0fec0e702ad06de0fe82bd01221e8c1c494af031606242d988ed237606dc103828f27f6468c15287eb0ba246b411187b90d921adc11795110c120b748b9865d01ea501a111c7a30b6617448d693fb040e0e248dd87612a2245cc04e8ebf28de1252104c1c704d506de04887a3071252bc47691bb057a062c2d9818903fa0a6436187b90ec61d6c3b081b70542097c11194e32a9608240778c11003a17f48d681cf02e64ab2608d47d004e072408b92ac836f024415e81fd05321f3c1368c2727ae1f2c1a2885511ca30445d78c451b1606dcaa88d4a984f2dbc6428c1519b606dcab048ed857a06240fe826d072e0edc1dd83bf11da4f5c1a2885511ca309a608cc1129fa32c2613cc451b162b068bd8d4a91db2dbc64288ed18290bde030806504c107f615e80910f460bdc0fe82bd270907f60fe82bd01221e8c17bc18b15821edc1c482f717670d841628236958316cc1c487b9046a4052180d51919ad07f615e830106b60af40c49467057a02440c585b30e8e0e243618cd7046e028c3dc93d7033e06a43b1911125a244245d7834510b620d456081b500f207f2560c48b184d1d1e9658b6f04ee305215ec3df0e8d08a61c482bd045124b67a981db1ec51d1e04887a30e8e52bc40a8baf01220e243a383af051a1f4c3ee82070f4624b40ce82a5176638040bd8f4f04ba1964979801d00de2b040bc94a30ae23fbc11b4f4f87120ebc14687a327f6081c3f994270bfa3d3a700c747075e0a3404883890fba1f4c5d987a3125a0a9410381850b66380432c92f3003a3fbc11b86c929453fbe152838903520b14a5187b8976702443d1892d033a4fec1038389239609845d986031e9f3afc0d3823701424afca8346038bfa180c37e4e01962e1fcc0588d8b1b06462c6a54bb39b164d1458b492d840e0e241b680290d3220ac11b80a103522ecc4968e01146d24b68e5925312592ece5d98065264e4bca5d9c207299e09823a3c0910fa61d1a012c015004a03fa3a3cbaf07c21d1a111c38906da088c16b47c5a68200e400c80fe8f0b0cbc656474781220e243a3814d07621f745d987850542538c62287c520461bfc6c595791b051bfe32c86fe8f8b2ecc3c282a1255a1f1408b8111029a28c4a6880792a791e165d98c45195a0cbc0db95690f0936b62e7811902f11d1e04887a307120f5c3ee81851766052c7a782a106da36b481187471c0255ea6d6cd8b1b5a2c5a7a7cbb32aaa0cbc622955721b649dc7f74e018ca656026d6c5c507560a8418c92ad0ee6041ca7b4bb384ee0a246214af5870238024aec1f503f2077c87642498dae515a048c09104920ecc9fe493187024682476c1b72aa6336a124c7e707ae024612488ed012224c457a895d03112bd647687e695431dfc0868f4e951315fc0bc4a77862a45ca048c09111da092449891cb151229dc37b87ec94ef29dc57a4a89849224c48e5809111da272c4e6814d2a761fb253bd34519b5296e1d585c529ea515a498c8ed04920a3c3f648ed87be23b4124828d126206640c2814b14ee070c0e288150f4a1f8c75b8a3114b529de12488ed030a0a344988a770cb2071c93e87f294ef052c0cc820707124bcca13801d2a761f8c3d295110be606a411b8db92029296eaa387a70f52182251bcdf71b8236b40fb8db091db09240a68389051a24c40cc895d0fc63adc47682a1038a2054a7187a714621822476c249051a24c44ae87e302f605341038d8911da099c9878a3691db25745d793432046066403593a50bfa19743298d8b02de05d405e8207071201e495393fb1d7e069c11b88ed0d321b140219565151211e43a494830f5a235c47088e5079e373453b8e17154125760a682070f4a542440a9429274a01bc24a493187be0924146895d040e09848e5893124fa007400d806114b61f5c392953b125a2eca52dc2492396081c130927d003a36241c487e30f4a1be437d8a5b029654440d482370c52405252dc20704c201a49568061003a472c52d8ac124a624b49464ac1801a))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc0af91ad1d7e009c24a911180de09922fac21f0dee45cc2e8838b02961e941b6820d2376024439d91110bea17bc695879701ea03bca438ebf02f1444639d9110a74304fc3f35381a9f21f0a550c07915414bf609f9385043d09663e38258a5970e2c150815b05b549860cd819904c544461248766827f2ffc1c5813f054202446a7caeb01ea010416b4aeb87164b2a515c1c3287a01a4132413f9b1204fc6c184b31a951e162e687cc84930e2c07c90d8827f087c5ff817b01221c243eb8bfb146209246a786d70e421c94575813f033a0a949448ead0c162ebc13e8785222e443c888869d1b1628ac5178d4b095a4eda6a7c17b01222fec10f83af027e0d84133826300d647c45d7827d0f0a417c6568109162d04fe0bd838b0fae087c1d782db01c602445fd837f043e2ebc3c28d8b195a04fc58b424997fe05ec3eb8a3101222fec1bf821f075e1d2497e86d70dea1bc457582490eca1d747568e3b24fa5232575ccb115d64e84a2b83ab0b8a4982124cb170492353a97ec09117f6087c1d792fd06c20b149c04e4384ce390c131538184ce098c0358baf284e09f43c28653212e443c99c931383e63dd297ed2fd17fd4c3e061948ca5fb02441c58bfb043e0ebc0a58baf04fa1e1474d836d0402239c693809f2597056c93dc2d71a5606c26a7c8d7288909268c68eff0492353a403c06124f904fe03c81090492201c09f4d67aa6a54a2694c62d0da12ffe0c58bff1b11325e3d492fc84b3096418c4bffa59606140a6927b05422ffc10f83af0706359c0488baf192e1c946948aab261e16fca6f4c97a4f60e0c1508091192e1d2416c949514ca189c3994c97992e2ffa985c25725354b2e04894a8a4f736245ff821f075e02446948c3aa46f132c2a985a907fe140a176c785175d092647282490f420e8c0a4918d11ca534c17680b1109208041335211822e0444013518b95b201bc1304eff874648ba176c3a50b8a38a4176816a9acf2ffc13e8bae9a531d2464bc34b155530ee5fc8b18984f1e9c9854bf9807e010416e4b8197022ccc1418bac970309f41448bf895b32b641334b19a542029400b820d28fe2b661308aaf8cb24bca467c5a924211a3e46784f3170119d633a84c28b7f4ce401b80170149159603c8b60843f16fc3d18aaf03123bfc1df838d0aca052c56c82a106da080410f80910f9e0a5c2e88c450b66237c191868f011a3ed43dc82130f9a0b443b1875b0ec21a54184830b0f1a4cf42c6849507e202c466b801907360d1499c885504be20f45998bad048e1c34a314ad9843e0d04557c3df043d16fe6c485650b7e05ec10f82ad09e654aa3e5c4ab1a511bce01b8c3b010516fe9c0821e8acb4f9c10f451f955e039c6b3421f95b2024428f8eff0f9e0a5c2df83bf11be15943d1838b0296087c150836d04022fec1808cd706e20d1442b8c4507361bca10fc5650b7e052c1c5851f0f463bfc1df8ad901221f3c14b88df0b662fec58c87b90d32335c1b887cb159a4f5c42b8e951d3220e410f829d1096080c6224b198122159428f8ad911be3bfc3e782970b7e2fec1df87a30716052c3a48b1906e21f2c56693d710ae51543798201042e0db4162909696332b6466b4b0989a61632379ce9910723a54425829d0de52b668c585bf8b7e0622566c371079516fe56c80910a3e1f743e98acd0406309c2df4841a31a20f40b48245020e06d418b45bf8b7e210458b4ad98a3e1f4c6248ad90fba4b2c621451fa46e147c3f64837903a202c0a0451f812248dc6228c270aca05ec28f8b1917f915ae39e87668a3f15940bd8bff06fe3114101879f1dfe0ecc0489237184e360c350851f106e511a28fcb17074e0524584918d0ad621240b4851f195a0a740838c96a46f3bfca818eff0fae263e156898f2a5527be0a591ad0b6227ba8c5c17b0ac94366695943305ad3bfe0488c4517f6362c73e8d4a9b0b17141d5918d11ca4362695c2d70c620b6a66dc173246d311e1db8318982b01c409246f38716056c3794bdf85423bfa46fcbdf11be3052496c203188d210605a8d8b125a21049af421f85b20db40cf8201043d2c6658c8d85040602d46238d4c9637183433d4a6585b218b4a4a48cf80f22ec2357d42106d915960c5856514d6024453288cf0fa61aba351c5af0d45237e13c8273179915962b2818a8d471b043dc4565828e233c1c688df012249ec6228c270fa62ffc1be820323162c6c14e82a119b621243d085651b0e51a4409883b288e1a6435187b90b5e34aa987d4b516354b2e0648c30a4f71f7446742f585ea0882467c8cf15551abe3578aaea3430f0c0c54cab873e0f2a467c18b1b1202446228cab184e0e0c46f8bff0406233c1508b1aa3330f848124cab995636228c5c37d101a20dc0aa918b04392c6e1be82d905b6067c0718b1a995731141c1814711be1e7c1c08bff04e6080c76d880d102620ec10e819f05b20a7415088490fae336a467c20306fa024461381470f3e3b6c406881310760874467819f19560b641d094bc96372c6c0aa518b81c653c280ac04325413fbe2e7817891bf237c0c54d63a33e0f2a554d19f2339237e46f87d31556237c3b18091188a55a45fd827304061f745548e0928d2358c6b385610db60ea48cc8e809553080c139880d107a24b2546c48b1cc924b66c58d8307521b6c12348df91be) (ReplayFast.packedGroup 6 0x43840fd8f62aa3354647be81e51ee954660f381e3221d545e8c69516a9db174c0c552ad80d201ac956544d86e20dd44c04b29a9da2ca28cfc38b02962f068dd944d06d92b468cf834495932b241398ad096532f0413b827316512f065e0827d1679543e2fd85ef0ecd54360cb819d2a19358e1ba8d632a39543630385f72afd226e8c9889a958f09fc13c8ac6aa170e9ca3555058732304aa81c4b916f153f6a758f7b026e409aa7bc2db0e7650ee695943aa9eb418c7bd812b204d53c62a3854b1abd53b613f8279050a2c92a75d10d1eea04e481252cd802e4b32a72c4cb1c5553861b682fd04c146461ba9190a9a718c43b454d18c621dbaa2ac01f002202a2188c30b06790aae18882aaa087003c82152b180fa51528d6d1ad256216325c0d55f03f62e027e5cfcb1fee07ccaaf54cf9fbe3f2c0ed8ff68557036c3a182aaa98706845b754bd85ee0202a5bc59f288952d603791f0a6bf0ea49af4a9781ca2a5aa54c5cf258d33661da8cd8a91f46346f0548d878606225e4c36f06e22f22a37c3750f65519e021928ea8b713442c654559ef63df42238f78a4ab196c92a544784060ddc42542bb86520aeaa22c333273239d2987c02100364c3aa20c39106d95086317876ca80f18b436754058126121a9fec01f00320312744d48f1d114f9e2d4858d0922142a8ead1d51ce90ae61bc80e5057239d237dc3810df54f5e0958f74a78f00fc07e47458e8a134c15553c387221b3417991b6998f0a341d78cc6939b0eac4e653b785520c629d0c3b523954e6e1cf9380a6eb0a2c400536f8bfe181437e5335803e00440535331803e029a422d18d11ca211298ec7510b2e03a48b552fd84f24b2e1b9950c952f03a454b4d8795d647147304c49866607f473a4c319862361c6244c4387be444a618d2cb18861b6461852cb8db65482793c10d1e4d4a2e153831a9af335e442a4cb187320e7c6585273a31a23945d6945701621b5c13551fd8e761e4a8ccc3b92a35432632886089b0f53b46c35043801a0312700c3b71c0109661b082589e4f0e943bf928b1c2d3b7e0e182609c230c341304d8d840e4ffc11b424b84964e6a6bcd18d175935360f9910e99b346344728d8506c22112663c20729ce23a440d8844901303944044c3b8c4619f42fd8768970307bc7e94841874e21022b2c56520492c662cf8e7495eb194c9d24aeb86f2166407581569087132c421485187320f22422c3ab23f9210e3b985388df72bd48e28eea8df30e949ba46ad809249ca15cc81110860ae22b2d3410072006407e451f8c461da2279c01100320202179c23705db01049ef42c583da07ac7c4421f808200fc16b421b995a362c3bf8d7681eb0e7c9ba40918df24322012c21b01ea0e3410f8025031216cc162809105421fac176814b0f4616cc2e891ad071a0eec1508c9723761d84a3e93310df645ca048c02501220b1410d80f505e6087a180c6590df90bce0c487eb0682052c3d185b30ba246b414d838d077646ec6a7950b198d0bb63dc815b28a10b1607a87ab2a0a0094180809105e6335c1a2839f10aa216c4728803263a352c422889e8437062c012c3df01ea1f4c0124169801a03fa012c169054203d4048821f15d600941c68d4e815f0e3453287b8804b0f841508185071a0ebca578c970f4646ec0578025071a0054a3e821785b6011416c40af85420714956831902de19541324025871a0a8493d802514ca1ee42d78cc6804b0a841c687a30ec61d6c3b08025015e1ab47ec416981222bac10b817b170205a210bc09107c2087c1d78c3b07c202445758b8101ea0bb474a8e99043e0ebc1c687490ec6515458c829d058e0b148cc909717f6147c10d82170b7e3dd42b284f32a660e94428937496332c6401f90d8998f4a5ca878d24997b005c00680a8995f17141d5816a990b0e343b185ab0f712ffe01b93c0975b0eaca694aeb8fba03d2544c40b01f6479a4f7c4371cc905a698e8168939b0f248c79528931f4f5c642832f16dd25ee8b9830b092903d607a8d88849f05341da8307049d17f62fe865527aa009a07ac0f5131d093e1288a89049d211625180d28de7109423e468f8e924cd207ac3e101e913ce03c8bac894b189c31182dc81eb0ab407a84f306721a3c25244f381ea21141a044a59b1225ec42281890fce087c3f686f722e603d419182ad09e6335c1a2885b10061bcc7bf8d4b1dbe12547938435094a3de24bdc09105e621161ef80f482d332b458b8d4b0746042405b81688f6b1b5c058826482d3034c82181688f2f18042fc87968beb154c265813f87fe479a07acd8917fe04fc07a85f5043e0ed4150838b029602440c492cb0e921f9c3d285d106da0804422897b0f6a27ba422c1890fda0e2c0a582a10dee45cc9e6936f15d51f2e08b943c8beb0244179d42b02bf17d45e640f581ea04fc3f640f5a5fa04fc5ff821f012203d414e836102be2ff46578cd9073206241968d4d1c22215442287cb04ce098437b81b51b1a548c1798d79020e3fba3e5c21f02ea27343e5415f81ea0d8497e813f17fe087c0c493a10dee1744133821f139a02449e1815e939b0a8c1b2819d0912027c4f78ebe8beb09f45b741ab83560b720afc2a3033a27346638ebf013e12ac65e40f5a5fa04fc5ff838b0296087c9d087a50dee46ec1b6820d031217442fa82db01ea)) (q (ReplayFast.packedGroup 6 0x57a46e188c10bd217ac22c87111b7e13dc6e78757118a230c45988ab0d5657ba460c1972bd636dc319955f1b5648a432b8dcb0afe0fb42bb87a90b120dac92a8dd32bd2370c0c884370a46136491486370d5a0ab422c87111b7e13dc6e787350eae230446187ef11561a1caf7c66d1b8e07844cf8dae9677372c6d5836906be098c6d781e1167557ae22795eaabdb20cc0e055ebabd211446e18437298d57a60cb862721912cee11e8b3aabc7573476254c59d8a3aec7658e130e2e5312ad8c02f01a9557e3d487a707da557a761c8b11d861aa2a68c69b000621aa92bc71d27b539762958e5ca3a756c48e993069cbb1e9c3d2865d0f21115e22b8e5d1d06534c7488fd51d26209c4558865260e1364af44fd58f4e1e94af14e5d87da115c3d4858906d615fc2bb819724ae3a4c92a862d0c623a2c74887191faa397292bc4570c2200bc3d387a30c7652848f988ab1c162194167930724ae1364a688e90abd3322c70595e7859e4f926f9c7a70f4a37caaf2c4591b7d578e32d85270f2134a63d487a3005608d469453078c22115c98354d38f4e1e8c16894d2abc30f7c3cc55df8cae3bb2aeec0d11d554de63d387a50f221e4c28782e326f104a690e8128abb704f477e55d9826e38729bcd37924e143263d487a707da4322aebc041045a4a3aae7c6110c1a573c76e55d59d0604e470555cf8e5e573a301c7a50c05574e27b8766aba31ca474755cf8f521e8c1178d28ab9b04c471e444b8896115c768470b8c1a1c2aae2c36906be098c7518e7f1dea0b9cae255cb8f461e942ef87e2887f572c6df8ee9087e3b52ae5d5cb1b6e112476855cb887611546dd555b8f4e1e94aad55c988b2113c76a55c78a6e1e52ae2c23d1825570e27d8766ab830cb466e55bf8886113c76853e38f521e9432b8706a7b71c4475953338bde1e42914c7a90f4e065c1f586330c1146ae30a84dd09160fd2725c7a90f4a392c73b8ebb0c7e4da49d18ec90e1220c2725c3ed0f521e9c0cb8e4b0c1218dc32b93e324523b82725c62d0c62392c31f8e8b1d221c649994e4ba3564f6c78b4df19d063a9c7258df0ab7b3bb476c843f1b8556ee308860f1dc519d6546848b0ce956e60f0805f015956de10c81a2ab6b015c0f0823b01594d36032934cab6718bc8ca55b18c2210f495155af8a22191c3c055ad8c7e19c2ad5c4390916185c20f800107f102b631f80ac9c2331840d08bda925b0d8470840bb817624b2a88c7a52a210bb616882ecab5308b446452718c9649c2a2fc39f0b7a517caaa55a7901e24c2a7cd4f9286d569626e8f8ea1df068419a9096a163160c2ba8502a127171c9ac4f5da1263d747c581d71ed9424e85881ef03c6424a858d0b103b243baad1c5a90a05073e03281ce82d300640b443a382120e8c40c51958b4215448ca55a1853e3c9a6bccd790689567e1408accab3b0dd414086a1281e2b32acdc3c329d95666328842cab2f1ad4a0455958d8e1d7c3dc48dd9cc21d4446e4fcb80d6488a5c0cb811f95564e1d48ddc9d1b07847464f03841e3c0a8bdc3a922f51876018861ca9170de4a45404d83ce01326ead2611ba9414e0349052ab230e2c27f94ef05bd561620392a7004d54e61b99584aa5754aca9c4dd18c4637429ecc5b927b21752ac7cf95089e3e7aac6c2d9276a0b5aac5c37f0f6156260fb81f503d23d6aac3c34f0635514e1ba9452ab0b07f40ac55658c4a55927a7c4f91e9d560e3178414aa1702d4a85558180de1982abfc39d1bc14a660379298aaf70a943ae8696a93302d4a4c5579802e0034052555f8cbe1822968c49925a1084610884d69e57033c0688f2aaaa7554c8908f7b03f64432aa7d55d1f2a557c7cf4f69aa9e3e7c0f08f68aaef160c2ba8506a7b34f6444955758b7250daab9c359069e0b62ab6c0d901fd55860cb956082c70e240b18236aad716cc3dc456b8c5e15aaab4c47907d6100430454df84be42447558daf03ce39ca870d0e129bd40660359018aacf0d841509426a7bb004415180f324f5458605381a722c2087a953c4cf27b94906152924097bf05345ef50e1a54e07d40fc8ec492bb257487055658086104aab1c37302b15576aae915b087e458aab0c19b046d557e21e8f9aaabb112c22b9156aaaf44347bd81ef213955561ba8caaa87f1a640145019a87e40649c35503897a540aaa9d55303ea07dc7cf55539f0e07e48a055518c46189c16c554f83be07e487d554d8c4a104aaa5c77f19a5551e1cf8d6297670e245d94945928a09fc4a3554587be1f9aa9ec38d28fa1ee26eec5b91bb954ee1738b64aa73427486f81d91ef525764ae953903c207dc7b2553992ba3dac0ee8f88aa6b16bc24e5533871653bc16d82d9032e13faa95d52b1ed207547ac552b83d6077c84755278b621272a91c2a107720c5a9eec2a327b949063ae9240aa43151c2a68d0289eb524436a44ed89ea13b29b3c38926cd2a762c985950b222a72968c62b25a1531e033934c903316ec40c816aa2f30e74a635091859245e2292c7a50542149215ed0912a4654840ed81f30579548e84881fb03ca0af2a90cf5503ce4222848d0912a42075c0f782bcaa4343b40ec8f88a12342bc84881e31eb5546ea8d952103b607cc7b455219eb2079c847551ba19a3e7c0ec90fa959318bc3b34ac7958e2b22a8cc36106a60b7a870d51921b6) (q (ReplayFast.packedGroup 6 0xd722f4c48b0e1a345a1aece8b1d5e1c5411e8c32845f194c313844b0f520da43d3835f032e1c2433b841d09161cac7458ef31d5e098c11e8c1c80a757c43d487a3045e3b64313805321523b72029c22f1db21ea43d280530e121c34a558ee080a70d74770849f06ba3b84321844b0bd222f443b841f0096014c301435d86ba08bc76c86270f4e1ea432690571cf638ec1148ef31d3e077c301d0bf1b6d17a61178ed90c4e57c422587a90f4e065c20e8ef31d3e17a431b864d0ca63b8473d8687261917a63d487a70f46182471d8a13140e1a6c3928ee10c861bb411c823d244639ea20ecd1719ce27a433b860886bb08bc76c8627089637a4250841d10e60d747798e9e883b01643d387a5083e107431b86470a1e1e44772435d8f521e9445c870f1dc20d3632687250df908be11495f1089618f41a68de9083621dc456835d1d3e08bc9fb8edc845f1ea43d1862d045e1b521aec44b03ee07e438e8ebb1b6e0224add866a869b18f4114844b069a3a7c0fb81f903c21c7475d8db71cf600ec0308089261256ec772866b115221bc18f95fa869b0d3431e86630452105c22587a5258636dc23c805303ce4e9c73d887720ae09444568ee1183a33ec36d95cf0cd50d36114849f09423b846f490571cf6079c9618db6845357c42258229069a3854a12835d1db218f4add867f1dba1c5c33788a910de106c95f8de88837016425093a686bb08a4af8844b0f521e8c0cb86270bd2180c76e89510d9d0d36114834d0cfe3b721a6c0e3045257c422587a90f4e1e8c3d281970d3217a476c863d0c1a1c5c33788a906ba252c5c38b7917061a9c595822d0e661ba41a692691dca106c73d46e9889615dc3d185850c6206a428594d11dc50d7611485e91db218f4225841708ea11e437485ef0c620d74772877926f239ea3bcc0e310a63974a62812d1c690d7611486311dc617bc2f48ed90c1a18f422587170cde22a443780e32be20d5c3d187a506ca0c7c20d835d1c6a39ec82b92211bd234aca6284a1056a2d42374c5e904523b64306863d08961c5c33788a92be21ea43d387a30f4a255c772835d083639ec4b29268883721bc38283e5032249d493887790efe1fbc5df869b17290d76306863d0e2e19bc45488b511560f94770849f0d0e1ba420d895306b9255e11485e91db218343d487a7032e2594304865d0caa39ec33d8ee08bd308a422581970c4e17a4301c7a90f4e252c304864d1dc2127c5bd45e98c4e08a43d487a7032e25442f4870d1dc21934301860892a31ea43d386770c121c94770849f12ad17a6b038bb4845357c45ad8b8d0bd225440718b8d0452105c2258ae509c62df423b84750cfe25625c6ce491d0a2e3433f8f0b12b258125c6c9512be23924742863d08962b942718b8d09764eaa742c7a70f4618c43b34e49abe22e4c2258e49094e2e72724cb850aae2eba5bfc3e10fc92546b0094250b0a15dc98385032be225445adc48b172525464a884d908962d6c04385570cfe3c2c31e8b93240a2ebc2538e8496b719fc6e391d31e152b9633f8f1692a3105c4a89605285a189c225857f06be1e941b2858508e64fac5c49347279e14fc030831b16fe05e45ad8ae50efe39224a8c62708961ea43d387a30f4a065c2458b7912a2155c30486770fc5582631387a90f4642a2b03c67712ca1822b01c22d024d4c1eb0094252be21ea43d1960309164c1c313960512b242a639586ce92b3189c22587a90f4e065c78b8ef31d5e256430486530c9a3a2c8548f1492b3252c4ac847309ba3c02b02c6270cfe3bcc6e380d11d5d4c1e24593072c0a021c33f8ec71b8e04c49748e40ac0b011420b847902b613cc07f5307a84a105c22587a328320b3c3168f1729a24c1c23c5601ac02580eaf88b92ac03122c33f8e1eabff140cafecf0f09ba33faafdc84f1c6957e62888e92869b21bc38287a90f4e1e944a58b890c12197432a8e7b1dc248c4373834c8bd318c42f455f78f4e1e9432e83090f2553465c38b7d0ea22d3a983c03b059e13cc08147538c221cd433588ab10ca230c98383fb07ea1d4ca688dc6abeb1ddc4354b5f9d8a1dcc20b857f06be0d942c28e3d0a7e0c6c28b82e916bd078e18c81e3249557ce3d287029f9b37e476e80590c223f3237fc7a90f4a094c37f5419808a50626afc5850aee140c2bf84170a6a3c5c76e8f011abe00aa93cc1e324f117a63d387a3284a17a2ae2c23d167d357e26e85111abd17a61148766889710dc8d3844b241a17a49abc445087236da2f4d1a7086e112c90685e91b761144768444b886e112c29195f0889716242bb844b0cfe1272225d3570896469c2f492f12a8b57cc6dd845b1dd14d5e22583570aee1e8c3d283650b0a4d5c9ff822d2be2571428382db0bbe5512ae2c44b086e189c340864d0c9e194c8d385e906be0d9416884f7063257cc77c95c51d7957ce22284411b7d57c633f85890aee1272225c44b234e17a4af7cdc3088a3bb2225c5e9234e497a21ec44b1b7610f46db55eb847e30ca92aceed08723b62462c45908823bb2460c8c1089a10e477448c19da2110476a45e9886e01eca6385e88ccf08f45a34665abd257722f4d5eb2bd210dc6e18db7119248342f486670c1a19946e386c5176917a6af58db72452195c6e581970c66557c6d584370a46136490684890c6e1ab415688c9042a) (ReplayFast.packedGroup 6 0x49a432e82670a7e01bc9098115039500be90685532845000e22581972be2000c03b80532bd20b4411494030cbe4d0c039955f05c6182c318834d258a09448fa91e308fe143c293802f07f203346f443f9891656c44318865119622ac1fc841d1e3a128c6ff441d883a128c78f863b25c910766ce8dfc87f301e45c5402f9db23c3c7868df51e220f8c017848b07f21a1c32084a30e6a482c4f285ec869b014c114934300e6197caf4800300ee0d7c1b2834d23ea478c23f85290a4e154c71e831b0256579c70e434d832e014c114955f0c62182c9a182d12bd2000c03b95f108961c5c1a6848b2b622194455841d1d6a115c87083091d7218ec335445796f2209c23f8fd51d711076ad8886511561c5c0fc85e0869b000c0688e9e84530b4402995e90006112c11495dd0e2e183420e8e9f1cf601441a6871304724f8c770441d85a2112c00180532bd208a4aee87172b6221944558ea51ce607e422b8e4a845308a402995e9000657c406695d71be908a616880032be2112c3d487a50e2e18341148e7b1d4a0d3445482390e0a3bccaeb85ef1bd239a43838ee084530b4438b8053000657c4225848b2b6221944558ea5083a07ec73b94d327ee18ec31c8e931d1e3f54114441d8896000c16887172b6221944558ea5091657c45c893a30c725742168c0032be219fc0688eaf2bae03346fc422f8e2219aa029c053045e19fc778422f80a63b441178eed000601dc23c95f108961ea43d2848b2b622de443281f903ce22ac7518e7f0992367477a422f8006014c768802f2be2112c0cb86270bd23bc430b848b07f2219c459822f042a0b4477a86030e12494a168c70d265908be0298ed10bd23bc42458003005e112c30b83f910c61c1431383e30f521e9c0cb90cf27160054304864f0ca61aac77c8e7f1dee49e41688ebc800757c4029844b0f521e9c0cb80030c4e57a47688dbb045e17a4778848b0c063bd420e92c30bcd180e3d487a70c9a182439289f28bd357c4b04422f80a6000caf4822f1d4657c4384871b0c063bc2117c5e90007014c0018dbb045e014c7688eed00763a8c9e88e7f1d1a1d4e4668dec8bcf128c6f6400380064fb4167c67f1b8d08beaf8960280071c3c001422d9d4e07dc76042299d2215dc2c285031d0613743948d1c800708bc1f695f108961ea43d381971b86372c6db860d0e2e195c1f1848b0c1218c46e7875327ee22ac45488651186232c06a91ab19160fd400180011b7e367c76185e710e236ac45e8daf045a4aac15682cf0eaa36cc0f28228917b0784056823927c521c632b934300e60b8c8f1850f0a4e1e046e947539b8618fc31d8dab1ba601cc962930921c22e4a117c70f045e36bc6db848b2be2575c6cd84a31a3108be3878db709160f8c6e186390e1a1b5c34c83ed2be2112c1b4835f0f460d942c2826d045e1ccc6148b911a5e21c4131804121c201b48eb93091baa534c0708dd31b9e0b3c3a9875118c921c65c8826d0dae0da41af8267280630a411f835c8e1f019c85f46ab8c6e193432786531dea3be473f86870e6a06443f741e39d7a0d7c1b2864f0ca63be40f18e7e8d4f213c71c434d83ce0144056408580761b5c22583690afe0d7c9a69373010a39fc6f6826b00c6090c60e8179016e2b4a117c239047a500c6d5422984522cb44a1869b0fdd08a634e86a7129a1fba029c7a90f4a08bc1a680530e1e122c114831f8cfe3c2a114c22f00a61c3c24588710e4208bc45e80530e1e1aac31e848b10e21c24114844b063e12847e648bd845e014c387848b0e5221c6af887a50c063c2c4a588708e1f08bcaf8841708961c3c30188bd1e1625443bc8eab0e3633ac961847892a31e944a5d1c71de522f620b844b0e1e57c44a58ceb08f200ec11788bd0f461e9438191c703620a343f2494b845e1c3c45e86ff2be2180c11487a30f4a1c5c74581e515d23b1a45ec70f045e21c635587798f520da41af87a50dfa1c0c32c82608e1f08bc390822f04521ca43878eab019e37d482b8e8703be4b0c6e1470f845e1ca438480530452112c31e86110d560c7c374d2cf08350c7e31e844b1bf20d746f1865903f207dc6cd8de510a648847018dd727f20c7a355c22920ae1aac73981f9258636aa355c22903ce07849618dae8c8f056c3e244c984a61964383435d9bea378c0f08dde845f08bc1ae867f1e290d76264822f00a608a4225861709160d746e5802f07f2219445586470e623acc0fa81df1d923a3ca1692f51c4204ac72246479e1a18f49fb435d80a6122c34c84c9045e57c41ae96030e650d76384844b0f521e9c0cb8627083a12841ae44c9845e014caf886031e2a122c2648f0d0bd23acc38d8d2c8bd3189c77944c980a608bcaf886031e2a122c20b844b0cc61c5c68b8ceb094211e41aed2c31bf908beaf88053082e08bc24f84c9089617a43018f0b0e2233d423c960320460d72301c7a90f46501a264c67f2be2014c11787330e12127c02995f1082e112c3d286030c2e122c3438d1b19ce279423a84790a82132443888b10d56085465e90be89931a1c30b849f0c860f94ad5841f249a218c02e85bd116a1fbc376877509920ea46ec46039e161c2424f86432be2112c020822d251e3f32117c49f0f521e9c0cb8627045e283c304422f8c4e127c3d487a30ca608bc36785e91de60d761b4835f04c6)))) (q (q (ReplayFast.packedGroup 6 0x161491480530cba14d446482ff0cc6508cad487a907d61e9c934908b24ae01241a684171aba13247598f0503ee3b2404494191e3a138471044c9810a0d3422bc49f08ad105e1ae849f1dd23be428a86a686bb3bd478f85111e090d3617f80030c66021429e9259284656a491480530cba1ea41f587a724d215fc2c2853524ae2324331908b1a860c7c3d28d55005e0d340e28ca10efe34a21a6c27718650c7e7518eb90a223a9a029c003284656a4319808524b214f417f86631192014c92b908b176a0c7c7518e731d663a9c0f2849f1d3634e404494191d6a1384707431f8006232417f8663284656a4029908b24ae18cc042853d24b207841fc8e7f1d063a3c0449419093e3a442648e0a80a7000ca1195a90c66021492c82ff005e23240298f011d4e3a0c362871d03c22ed2029c57f000618cc042853d24b2161491486550a6a508cad482ff005e2324225835f0f4a0d9418f835d069a506418c80530e3a0fe45da8ba916ca2ef4362877f00550c7e2bf80030c66021429e92590b0a48a432a8535284656a417f802f0c6e1ab415688c908961e9c3d18767063d0d762bf80030c66021429e92590b0a14d4a1195a905fe00bc464844b06be0d9426d84e106ba022418c805307f2105c3628ef11d8e3a2c997802a80a73a8c74d8e7300a63ae220bc7a30f4a1c741fc8ba716c62ee45db8e1723821eb21fcc1e103ee39da1a6ce191c1e387c712834d1c150d7677b8f171d6a3c84748834d8d8a1c7428881e1174d0c7e1a68f171d6a1b1418f434d8c1e0d3438e831f0cd61b144548ef11d1600ac437805f25cd0d367518e731d72017c39a92e724fe1d5a18fc71d174235740f095f91cfd0bfe042802f00060bfc238831e85ff021c04242ed9ba60b9c59d4085800656a404242d18bbe5782167c5d30fc5072e3bf8bbc810b021401780d10cfe3aba042c2cf005f000c9148633032e1a6401782d107f202146e1871705da072c6dd42ed9b5e370c1b4835f2abe195c6d587331b96098c0f086668397000c34c82d108960fac3199229005e0fe40428dc30e2e18340e5808b1b5e18dc20b834d1b560bb40f095b90caa08e46e988bb05fe368a1a6c3f9005e02146e1871700061a64168863307d61ea43d392690e66372c24f8d50839736bc6e187a906d21e9c1af8d9b2b6a36ac32f92691b761ccc6e58267079e57aa042c3f900060b44914844b0e1e021432c92c30ef21c240e58ded1dda3a8c73f860d2b69072e042800305a24b0c3bc87092452195432c83f90c6e112c0e584a11bbe380c6fa835d00be183433788bb1152375c382886f26fa4b9c6f841cb800648a404286550cb20b44387804908964b0c427835f06d209842bf87a506ca16140bc853f06420d3423781cb09ee033c6ef8dd705e2380a27bcc0d04ee2d720e5c35f06ca0c847538e731d7238b428882f11939021634c836905a20fe42bf835f03961ccc04292c304ce0f3c6198b9b04ee378c05a8741161502163878ef505a20fe434c87330396000c31985770b0a0214232846f1dda3a8c7748457173607dc75e808928323bdc70c85070993138469c445780060214232804909461d4a042d4c701090fe600182d1005e48a431b844b0cc657a4326865307f20bb420ec471010d0f3e250849f1bf90d366788cfb1912043c57c42ed9b7636bc6e58dab0d0e127c11e931724610b46ad4800280ef15fc1af87a506ca161442783172b8d014e0f2932e805f1a64001802f05a256a4001922900a657a432b873280a7000c914844b00a61934329867719ee0da41af826300ee0bb424f8ea303be39fa176ceb303be3a3a03bc7a5167e0bb45c440538006232403b92290d5a112c3d187a508fa1ccc90686590dea028caee805314aa2dec59f8b871712167c1c08159079e45ea168c02f00ee000c914834d06d619941fc841d08fa0b4220ec57f0b0a193432786530a6a10740688ea71d463ae424f85111a8510762bf85850a6a3acc77a8f1f1e0a3a3c0ef8511174d0fe638d870d1d561934759436b8f461e945bf434d805e01dc00192290d5a18cc3d187a5032e198c38b82d108fa557c5bf86570cc60da41af87a500a6098c5dc8b9b168e0bb637380d11d650b4600186330896161490685232b522e0c87082ed28324d82114c0030c6601242bb858529a9014e03b836906d60d7c87081f929bd00be2ef800300a600bc9b280030d5a0d5c1b2942309ee13e4af082da83971c5c3868f0c81ff1e943d187e280a7177c2ae802f8d32000c91488c900920fac2c4857f032e00bc04d80a300a6148c7a784f7232a03fc1148655039508a6001802f1192162434c809b00a6148c07f835709ee1ab41b28f4f05b6465405195a900ee48a41b4836b06be08a432795f705a108a6001804907d615fc0cb81cb8452520a07fc00324521ab42158529254e484a029c003119200bc051809b2b5248a4356863300920fac3d3857f0f4616140cb846d08c20ffc3b38053039603fc32e806b0a7e521c06140ff80ee0da41b5835706be0d9413180c5003203fc16d82d181a23aac7518e731d66537c58d41cb8caa14fca43941080a7000c017855508c211b446480a3013656a4914804907d615fc2c2819700a6072c32a853f0453521c0c241cb8afe0d7c330852b02f20612029c003245218cc1f587a906d21e9c2bf835f0b0a) (ReplayFast.packedGroup 6 0x1e9c31a8f170bda18dc31f860903323a2a2f6c0031cce187c3d193a311560ff660e8d0c839b005400187a906d216243d383570aee2c940cc865325ea57dc304868326024adc30586250e4a1cc411b849d039a4e9417183fd0bda2c6c5ec8f151cce3c5c0158e410c820b44780851510d12f662458cec9637000c72b8edd118308645ed45ed8aee162424e85ed25724d5c8fa8ed08bdb15dc2c4849d08a2113495c82d11b7d0ff60018e511d663abc74f8eb51d72063c01a868709160f8c32087350bda482c54683fd08a2383c9f48dae839b0054592865326021a0c2bb85890f4e1ea40cc86090c4a1274398872523ea07347598ea319163abc74f849f0916339a0e6c015164a194c341873106d21c941af8267039a0b8c911806523ea4bd42bf817926021e9c3d481990c12189495b95f705a20da41af82670f4a230458d8f2b17b2307c0f58dbb1b9e374c32185111b6e21a601a8868983f23042c285770a06000c2c4857f275e283c7eb8cee97b32af45c48b3f16a22dea592cb25264a19442c485770b0a0b4498d868326024adc281849d0e622f647538eaf1d3e3ad4245844d09ba33a25ecd31b23522f0e1b4835f04c6000c1ab823719d62c6c5e1844d08a236fa5e1cbc317b2086461095c51d152f662c285770a06000c7268a0f047a307a5e1c5850aee140c5958bd91842283a58dc00306d20d5c11b8e6b1636372c7828bc308b62caa675c0d11b6d2c961688b2486bb39cc7578eb306ba3a7a632d37d064130860ea81eb1b552d0e0018e731ca207646d74b2598ca09bc5924b2f965e2d0c61e86d918812d0e37386dd1af92cbe6a38c2f0db6350a137c5850afe14d4001836906ae0d7c34187250e561cc41318237063e09bc7418e931d1e110424f851119e10c7e2c2857f0a6a3a9c18f8eb30882127c678426f965e09bc5e1823d167e2d0420c8b429787000c73582191e2909be00181d504de397c737851108823082597c003165e075472f8e6b1cde144411e8bc2965f2cbc595841916612c96001836906ae0d7c72d8e7f0d061c94395873104c63bd411b8ef11d4608f410c81d5164931962bf85852ab6319418582d10a6d322e21c8e9e98cb1e9c3d2864f0f2130a613195c4983b00d44328825010a1d440d24c0d80ce4cda4f1c0030f4e0d5c3d183650c46278c28f4bbf86be0d943b9831924952ea61998942972b132c2a885029723141428380430c5e12442084b8da182463c9af4b8b802a0ed410382a1102a4fec0a8821f004e4ab476f478587661e125bfc36106a60b5a5b1cf8508863e2222bcb5906662dca225c45708952d6e96894210f71268e00a89a296a70044959473b8e764eda5a8d17b231248ea5a3c28506892cee13f8acc965b174c3f5484b86de212a29ec3730a792c6e75981eb1b952bae1f08fec94af0eb452b4ae586724862569c5b91d012b061d7828d2395295e19c938694630f841ef909f1efa07bc8874883a5d6220c0f481ed03aa43b2441c88303ae2b02509c5b928e5283e0018e5f1cae13747364a078ff21eca4abc36912ad27ce221845d1f2527a60f581d503da3daa4f2d089212e077c7aa4883a1b6076c8874015910628c42ef801493c7570c16b41b3836608da4cfc611006a07b49f849658f861ff4aaa4959873a567a4abc003046d254eaf68878887b10f4ade495180060da41ab828d046d2536146845e929704dc8084943aafe463ca4b48c38ba6523240cc5470216206245ed23307912226444948a910712c45074871853e0ae2433c72f0f71218e575888309cd212e19983c8904f45ac47183491e251d563618eb08d4f0e0c3534753a14a42540ef8f608e270dd48d746aba362055a353c2a106720b6a333c3752a4917861508339075a0c5a00ac5e1002919961b988008c6306043f24015802a278a301c5c70a6917a60f681d521f51326264911a89ef171c29b445f875e49721f5c6192b6d005600a83ea88ab5574224845f08aa4562223c5cd0b19108e21d84471f2d0fae27b83ea87db4b5421143eb87da0fac2f48f9508723e6a2f4c3ed07d61114228915689ef116c1f683eb089a11047c9401d89ee24c200ac437003a005404141938326065442545e7816e2eb22f0c3ed003a00541f5808108ed1396408888109c914f61cf83c889ef4714a6644e38e92038c784435d893e0d72270c4b114210ff627183fc89b700dc9d844c9a246145c83143058c76114c182445781d2039452b444b96a6039c52844178c2619ba1fcc5052816141a1aec43925b62a3217fc70d0d0e45f2114c61303da3a5a042c03507f501de32d88be80a701240018dc525c500be8258e308007000c042802f08de021a017c229000648a4017865d0cb602140248076805f000c914844b0afe1614017805317522e14044c4250a69014e017805300060bfc1149229089656a42bf85850112197c29a8d031a8a0ffc1a6c4ab1a4108b61c091b3299902261fc8e7303ca3a6a017c02f0a1e0d34044402f80060bfc114802f1e02267c753822d0e3a0d745da87211e0908a6114805286bb143c1a680891dd2127c5ce434d810a000c23293b2811300bc33f8ef10a2200aa029c2ff0cc6021400188c9245218cc1f587a90f4e15fc2c2853d28464964ad4805324d2197492b908b0a6a02245cd8ba708ae0d72044c57f000618cc042853d24b2)) (q (ReplayFast.packedGroup 6 0x215439c884883730ddc003819103720bbc14f85ed2bea1baa2f6c6890d0e50d2056c0031b4e076c31f841700da22a43828613015a4ddc11c82e31be64a446e992bd02de368a2adc24300ae02b2157c1cd055e021c6e142af839a068c755804f0006398c74381d9037a03341ee83230f321e8c3d28b67170e2e24aaa8d7910ae2af4407817d1b9a29520dec1cd037a0b4477e8659118906f602781a3039a156c1ee81bd0c6a17b422e844f1faa36ac73d866d055d06f60e6848d037a3f5404386d4837b07340d1804f0ab60f74246844f08ba110c0de8ee51ba63be4336861c891b021c30b41bd839a068c027855b0f4a0f743d187e50e5e113c22e8323000616242bb81bd0e9219b424e8edd1cae076c5b98bbd17762e4c1cf848d0e2519b63d387a30c5e574a0dec1cd0346013c2ad87a507ba1e8c3f2872f0dfe0c8c37482af037a373a157c35f06ca18741a08c650e9906f639a863f0322000c3ce87a30f4a372c6d38d951b8e076c343870b115622a4412886b0e0a00140038a4913aa291445281a5037a1ef41ba83c7055e511c42b461d80060d5c1b28067268e49b22adc6ff000639cc72883010c7e076c92b845d08b2113c309866d1b5e3a9c74f88ab11523f5496088250e0a3ae475a861d257a383c71685290ab51bfe37f8eab0ef2116443447798dfe1de2434c2d11d4d1de675580031ca239cc0ed8b848dff1e8c3d283dd0e521f92374c0030c26183c73646598cb23bf4226845b1db20fd46e14659ab920fd430bc45d2bc90fd60339388809f068c0e6804f07ea1ca437f43f59d560b4432c86171d4e11642bf85851bc60fd49108ea31c5a14dc9dc404f8346073402786e90e334f6c75546e9809e1c243d187a515d10f3e786849f1dd9013e0e681a30ef20f3c5ff8dc3009e03346fa43cf839a068c3bc91f50e32000c5ff88690c7a013c1e78b7b1176369c6cd86130dd122ee00181f3019a376a44dc0031cd607cc6e54869800616242bf85770f4a16146dd93af1dea07cc5c48b7b0dce128c59f82511bd9214e44d88568ef31c640018eab1ca23acc1fa8ea3093e2dec0f98daf10a60b4418f43f580e638bc2bf858523ae4c241fa47198e3247d43a6d5bf24a91c668fa901b0dab497caf743019d56110c75141a38346499c18043058b3e54e2180c1a306024d6c36a81cd03460c04182826d05a60da42bf835f0f4a0194033806300c205e413087070e32033c6fc8ded1bae0f7c10c88bb158e39e45ee4719819e377a383c1ed03aa3a1a36ac1cd06021b540338061019e18ec6fa46d583464d6c180463b888637b231ace87088639fa2f6c4591d05106e2c4857f0aee161411d949a860b00f42c28589000615fc2bb8e63060a4f249d7430580060c140f093c11c990c1600184431cce183474b88a910de106c6ed8061266d0c0613681a305a6073400183010bda0c140688da6860b0c1492f81ed165517b693385ec8c2f1ea43d2865904ba1c1a180c1a3039a499c18085ed81a20ff60018da70432371a1fac2d10a710c06182800304da0b4c93380d11b4e07b438e830102ca1ccc59a4301860a000c13682d301a2369c0f691f51b3609b41b4835f04c252fc6d542d386ae499c4ab41a3839a0b4c76c830103460c160688dc28347000c10a8e630c3e00d45ff8e8703aa068c4118305181a3bb2182c86f08724e7c4698df4860307341698ed90c2e073416983010006398c0f58dc303aa2ffc7434301839a0b4c76c80031cc6187c01a83f50f521e9c2bb87a30b0a0b4477e83010daa1224732886d0fee069415687692bfd0c060e68efd0aee161431494912bf90b4e1fa826d0bda0c041698721266e01843bc42d385a600dc9e080831d1e01847468dfc85a71c7400183fd05a6078472693e910a6381c737830505a2397a169c639089e1c742bb858505a60b44507850316f90b4e00187a70f4618a43b3876909b20b4c9d58e0687fb18e422786110e3a1ea43d181ed133e105c24488ab115220946f782150daa18a486883fd019e37fa1fec035104a06944328085031e0f8c3d187a5183a1d346888cf90dbe1fba180c3f50bda113c38e87a90f4a18d406883fd1b961c8418043fd8006369c0f686110f521e8c31c9369133e22ac24488251bde085436a862907fa373a31ac63501a236aa31ac44f0e3a09b41b4835f03c22e0c3908263167e08f40688dca8bdb33ac0018e570c2607b438e80370bda3b845ff8e7b0cf64f2476845ed806e1c84af993c11cf6000c72b861304da0da41af823904c2059476895bf2b710fd613681cd00060da41ab823707ea395c76e821917b63b6416895c887eb15dc2c4849d039a000c2f683f50c6a18ec245844f19d918ee00a800306d209b41ab82370f521e9c731821909161c6c5ea8be112e210e439995df0c110fd60e685ed0aee162424e800306d209b41ab82370e320fd431d863f089e122c5ea82191cde57dc726471980060da41368357046e0734731821909162f5430bc44d05a23bf21fac5770b121274001836904da0d5c11b844f0e32185c434848b17aa09f400187a30cde4fc4455803310ca381c1fa82d3163713643b548698e32185c01a821926e117b600187a31cce3c2c38e80350c3e07b422785ed10d24e8c4558865104a02140d284d9055a1daa434c63b0c7e00acafb8e8a8bdb005478580030f52) (q (ReplayFast.packedGroup 6 0x14601e840e805f00bc00080030f4e0d5c3d18365015a07343d28d0f00a206f4016800100061e9c1ab857f06be0d942c282d90dd2318408191f519ee489c29a8d0303c60c6c06a41e38f4a343c33180030b1215fc2bb858500de4e0c87092c5113618e436c86e70dbe19ac6858c2311520a3c12888b51c222e048be93ae81ab323c3bf83271d990216472917a80a307345c2402f839a06f40168001005e3b548fa80031cbe00d476081f10c261e9c3d18ee91d3a4a8c15680511156219404284d90ede18a406a8f00805f07340de802d0002078c1028613005e3aec76881f10c7a4a8c45588a9104a21bc915904b027a385471a8db7007201bc041402f8c26090475e863d005e07b40f98e9b1b664eec764822f0c7a22ac454886510de21848258e13270638c2017c63d0c260bec95191f31b6622ac4548e13043221bc01742418c261e9c2bf87a50b0a07c43498bff04de0bec77b8241006a184c3d387a310ca209404281a509b20ab43b7862901aa3bc2137c6130f4636ec6e78e9d25460ab4455886516360212120c8ab2942489c77c421981ae00e46d44205800616242bf85770b0a395472b93af040a2ffc6d3420583f60bea0f1d1f503790736246802c837b00b40438617000200b45c28191800606f40c88e54837b000c0f881e51c9906460f881db1ced014676082b31e0d00b601680510e620daa028c02d0002000c1b485890f4e0d5c2bb87a3010e073428f80512b961cac11b81e3032206f4102810325e2127410c8b8508a23aec1598ee28433000c72b8e6708a2122c5bc420580060da41ab8237169e2c9c2288445040a086472b931b1cb5081676e931b1de1078e0018e9b1ca2068c6d781ef169e11442228e9f26363a8a0dec191000636cc6d383fd2972373a0c8c003032236cc0f48da68323000c0f581f51ca9014600085850f461e9c0e6851f0aee06f431285030c421a0c39280511d4e3ad40d18e9f1b5e137422d8c5c80a301448fa8bc280a3000c1b48357046e1e9c2bf87a50b0a10fc02892270322078c75e8ee91cb63b448048ef683c7000c6af88c11caa369c09e8e5e80a3000c5e180511ca106f600a87a90f4e06f20e6c01500061ea43d3835706ca0b64aa889e3037b06f486486090ca6193caa2826f03c636ea0dec5ff0d0106e619689cc8347000c74d8e5105663ad20c8c31f1d45040e00181031caa39b415a8e068207388c15982b71c250136310804c80a30d74751404f8ca654fa026c72b0da100b6000804f010e000c7318ec51d5607a41ab83651b8600b408182d91e1e0acca068b4f10461c14028804d23ea10f2026ceab0006398c1698b2704320132028cdc30006398c76281e91d0e01443248f1103461b52081c0031b86398c7628eab03d2040c0dc91f51d0e068c5df8f108207000c7318dc31d8a3aac0f48eed032206f40818ed90c3e04dc70e81cd1e221dc45af41cd862a57320dec0031cc63b1475581e906d20d7c7438bbf1e224de432a8c291e1906466e18eed087a11243368efc809f000c73180011d8a021c6e181ef005a013c743805103221b540d18f110c9220b4412940d1e1e06e622d84511dfa19b476c41a39d8a4d8cae641918002021c0278e8700063b147318dc303de0d7c1b28bbf1e2206449b18e3d062e50020c8c0011d8a021c0278e870006398c6e181ef177e3c443d487a503221ca48e64191879e2dea027cdc32bc6370c0278e2f0a52576c762410380061e9c1ab87a306ca02b69da862f05ae1da2027cec51b86013c0018ec506ae0d940568191276a0b640238103027a13e477e4191abb23b12056cec501ae5762027cdc30006398c0f78ed9087a187c09b87711c3901369338f0a800f000c0f681e11c99000600187a503460abc00086130c1a1ba47288c0f1ccd000600081a3009e073437f81bd055e016c00380ad05c6000c0268191115622a4412886f07be08140dc8e6e840b000c3d28df30f2a143c9388e5b037300b490341918c7e1e8c3d2866f0e121f941ee93da809b0abc0d1804f039a1bfc0de800100b602b402688ab2b59013610281b9055e068c02781cd0dfe06f400080ad0c7e0644412804d10d5081602781bd055e000402d89488373013c0de82af0002016c0dc8006837749441e3404d8346013c0e686ff037a0abc000805b015a1e945c4863f00061e7433888a90e0a36d437082051cd6365c01681a5114a03341bb804c815b016c0568e8e83731e943bb8d0e80b7000c0f381f31c99001e00082af037a07340d1804f0dfe000c3d187a5000e3acc7358e8f07ba18fc02893770e0a1f944548709082d001e00082af037a068c00187a30f4a18e402d805126ee001c3828e5111520f743888ea50fca1cbc733405b855e18e400081bd009e000c7268613005a1c4420b88ab104a069445282ad042a013c02d8000815b000c726802d0c721c4420b88ab104a229410a8613034a0ab402dc2d123ee5752003c63926ee1c144548711082d000600a8087055e06f40e681a3009e1bfc19180030f3a36bc6d58dcb1b4e36541ee81910c7e1c4430981db082e19ec45588a91b7621944128705116a156c6cd806d011602b4003800100b606944528da306ee08549b18dd3037206ec12082ef04724a4414b811b0e5e10cc6e385ff151a414c0218db685df1e743d28c9119061ef437083c710d6) (ReplayFast.packedGroup 6 0x174c1d7826f040e0e0c61391bb01964fec11a82dd0c520abc1768ac10566028401b80430aee1cac12081fb0cbe11e4a814577875e0e0c065823505ba1edc1038c270c5209bc8d1807d0ba60abc17693fb0566028436785f92acd0bb611a82dd0c521edc8dd93fb0d161c8471986cf05f60b0e0518184855f099c157826080fb032c03e82c3046a541a161c3af070601f413788152346081c8c38bb30f7201048db85b3037d01f62bb820705da461c0d482c300f911561978f2680fb0bb403e8025040e461c02083af04de20541c181810bbe06fc04d835d05ee0b5423e41bfa50a068e3748ad880fb081c1769187035209bc1d793fb00820acc17786d723460e0c5d98577102a032c0d1920d0a46028c04d835d05ee0b54012817f232a01f40df8b1f28ae4624162c5e71aad06fe5918579196d01f61378815075e081c1c18c2727f6461c02082b3251205fc8d18bb30196465409185df03520bbc36b807d177a0b14687407d82fe01f4527945711de20842f38a9080fb048c66394e711d201f45768b1115422b0a03ec07d0df22bba0d1c3af0706081c613826f102a0bb48c381a927f6010415982ef004a081c1d7818102fe17740df826115b2068c8c186e8837f021c12e81be85db0ebc1038383184e09bc8dd80cb27f608d416e86290cd2028c04d80a109321ae41ae82b305da0bdc16a82af05de193423c845f11060bec01284550bbe108a334c0cb046a0b743148577075e09bc8d186cf0bf21a2cab345799b26043c6bf45778fc20092280c6cd0fc501f657c8abf00fa19a41448f7c886712c467b42c5aaa601f49588b6303ee04d47a542c3a95a494c56041bf92ba10ca065c26f075e4fec103803f05660b148c381a9037e0ebc10382c5230e0e0c13782c306da268c06582d580da01cc13040cb840e0b148c38383075e09bc161836d134615e4280858b093a4b8417b82d5019655845c581a9007e056c23e8413295e1f642bb949f1b7a11646e04577875e081c17b8581029a11544ae8df700de36849ac8afa8a030ebc10382c5230e0e0c13782c306da05440ad916088ab15dc55e42c584de1a640148815075e056c10385010bde1b2c95f82c504c1108e22a954f089a108c7c942c58dd24bca0fdc2c5146207ec0f8931283f73d4c0fd9096858b0b1438281f703ea3d6a382c2c5215e07e47aa42c583d20b122bbcb89170e331c52a4501875e09bc34c8029040e0e0c61391bb007e4fec15982350d160bb417781a30c9a117c44182fb08670ebc5629345177909be1c183650f461e9c00182d904de255c314876707060d9400182d7075e0da4137815b043e0b644ab862901c61d2400087a90f4e1e8c3d284fb0a0203cc15986eb03461f8c0bf84330aee3c2449e9345149515de47b9345122910ce06a84330c9a11d2137c38306ca000c16b82d90f520da42c487a70aee0ebc0ad81e30156099c13081a304de18bc24e46ff84ce498417d46eb86d2255c39082b28dd3005c00680a68dbf53240b5459d8b3a54e236ac79f0b2e2132368c39d04f2535ca4c46ab841e565a349d18f24751a262a385d48cf716d420d467189a6044c29c43dd803e00641ee466d8f121e0c06a46598a8e37aa324c8470022492231dc5bb29310bd617a94748c730dd4a0783ca8c6b0dcca7994688c3f16e42c887f91cc1139e43f84e68c3b0e7c425461786e61aac29e460981c6569a2f6c39f0a3f0dbc2cf8c4889ff20dc0b544dd83fa06da075c59901d6218a174c64f0e860352172c2e905ca439a173d06705ce4162246c443098621ec9d34015811600fc00a444984fe4e64a34443f81ca0ccc9cc8154887b01b421744338d16195c06a441b8b22175220bc5c7247d0fbe346808f090d005600a83ee87fb0054ac243dd802a54ca1e7c0152b210f1e00a936686ef0054a9e436b802a53ba1aec01517810c9e00a919e863f005427f4301802a4842048c01501210bee00a8ebe85df0054a8842ed802a4a32169c0151fb10b4600a94a6856f005485e42b5802a4f32159c0151ba90abe00a94a284df00546dc4241802a50e211fc0151d5908ee00a9486845f0054a424219802a524a0e6c01528f906f600a91ea834700549344103802a48e206ac0150c11009e00a8026805f48042fc8486805b00b480284a122c900b624f84a3200100061b287a506be000401781bd01aa068c08181cd0059068e9b18317114103560d18103000200b40de802f01aa0864043925f02ca11741b2835f06320bb46d9421988ba021c6d541a3805e035408181bd005e00b4331800106d21e9c1af8261034608641178e731bbe08fc74792630a4e18d2117c6630f4e08bc6f182431d66498c2938300845f1e9c11d841b24c6149c31d4219800200b40de81911691068e1b4835f04c206441b28319034619b410c82411d3608bc5a44241969208bca9d8eb8845f08ec2278de884330da41af8261032215043d187a51ce6377c2ef8b4917762ef45d783a9045d068e1b2835f06320da4130800303220d5c16c8b4916b22d940d182191cee39341598e908433000c1b2835705b208ec10c8de4845f08fc2c993d88433000c1738eb91cde3c8470182b304762ce2102c5930b72281a0f1c03f28390736043925e837b00b48fa808724be040e000802d005e0354331808721c22e1206ac5df07c21e62056c59711b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c01080a505de0f543478659118a0a5c3e788d5076e22ec45a834510aa239444c88d911bb280c8bd898c91b312c45054899913228d246ac0130042029417783d510d523160098021014a0bbc1ea865927090f561ea87069177196445d48c1896225ca45dc9cb115312c44e148998962285243dc2ef030921ae32c818890cf0e4c2d9886690a3256c423c4b9129d1a3e4a2828504fa25b232cc7db108e1a3c177885114760eec1da83bd116a0e5c145834510aa463447285610cb2282a428c68f05de21441db87d1072e21ac5238a3b2a6e24e2435c91d13322644064898a90a31a3c3e8884707860bbc0be83c0908f1f7c4e947bd874e24823bcc38d17bd11561cf839b1331029e009802104da11543bc80a68ee30ed4190468f8fa21f7c3ed87a30026066c0ce80210306053405280a707221de41b6826d072e0eec4878a0b0d1e0dcc1e5885511ca23142598a408d1f12cc4e7443f86e610fa137c199033609ba32cd22f01ea24ca304c14d0f461dc22c0c987139e2484a9b89da8a7b02d415944498b2618e21e3c28114650b9e1de886a859b203c44a865885030b9c48782cd14860f1c29e8199033a065c2c0868f11820a041a783190f1a1122140c1970d1e18244b589bd05021f544da460986e60e64428860910fd160619b89608a7b290c173890f0bee004c011860711310f1e52182e7121e17dc00980230c0e226452182cd05da243a166c32305ce243c2fb80130046181c166876901fa46542c083c6859b0b3446a43c790f6137450f42cd921e0b9c191814d0bfe17dc0cd8607033a14f452387a5077e1c143ea82bf078e0b343de8981232a211a29ec323073e14f426e8857101e290c19188a91db60e2416582cd232a25d2224c449180921ee1ce839f073224f4525887b1375218e3a4886291331da407e91950b011ef6191838914760a044bf471387861f92253c5990c690bb61c488c085cf243c3898a4305ce0bb438287d50b3e28ec224897f071226a4145944485db1c1419989a9071225fc3ea8ed314750b9e3ea8023003604841e184a70f7a0c8c17682e68f7b167c1b98939073a250c62489a4894f3734011801b02420f0c0cc881711c653343de83232a4623041c484a68f7b205c47194cd0d32203c42b819b032e1ef41a2826d230d1ef63de839d1266246c140c28115a222623dec59f06e60f2442b91931176250c499959d123516063de85811e11234e0ce819726a503ae26380ea8c131d2442b860905b9231607a917b132123060ce819705b2138c16b48bb92ee2264511468f873e0dcc2cf868e91530e7c1b9819d032e167c43f92a50c2d1a3e43f868f0c2d1c4e48783730bfe063430387911152291c1cf88f51486289c2de871309ba17b429e822d10fe215430a88e50f8650dc343877b0eea441a389c19906461c4c18e44498b3e1122454c90f148e22d429e885511ca22a245ac32d136d22a65138e17136d1ed642a918d11ca1ed23dbc1db1b551a8619283751f761ec2253c7b7065a1a821a4c4a706924c72452c5bb2479226e2c9951c90ff2aa41e44705829a1c1226ec37309b91ed65d687b528ad21ee1db8199033a046c50c486f873a0e6448f486b8dee098a434c5930ba9218e071919490c316e43e1441b8a96106a423c27f2732211c704890e908f241476d8a1e8e9b164c6b147058f4a0efc8dd45818b021d344d0452b8a56157222ac705139e0a0c4b642e788aa0b9a3dbc96d065a25aa173c99b066626ba172c7b705ca0b9c82f42e585e20b9486d47b7a22e0b94833470787ae1c1a275c4eb263d1c1e0098021014a1edc3d2817b148e24e49878a0b16a2264a003c199032e001c7558e5103b639ca003c199032e001c3838e628f6f0f643db46a193761a844da47b7833606743db836c8f7b1ef44d4476f83c23d6a3a9c7530ede43940ec8f80906f423c0f090cc905b113c9f8482393ca1fe67ba81d921b51ef63a88a1a8f6f004c010814b01491e760cd819d070a5584a1f836c8ef31b341c895608ee30ec41c391ba8edf07ac0ea8f708eab0e1400980210526394cab0474d81ca2412389c1990036008c0ce8121188e0492385d17b0ffa23622b0c56112811c1613f828b12f91a2e0b381828cd345ec4934629873a0e7c4a0461b873e129e2538e608b03039c07488fc8af30a1c4004577a0aa186c8614561a45e285225bc3791891129e47187ff10951156194832d13390d8e147875485df052c3d1839323750bb62ff81990c0e067418b831d07721e4216dc8550ac24ea216ac5c50da10ace8bc834484df0ed413541a98dee1f32065c65126d501f603e826f075e4fec103838306c6087c15980cb05b60b5c78c89a305ee0b540cb8b8b146e06a43ec8235804a06fe2588b9c83532ef494a814d158a1b5c2c0858714b6515c08388ef0a7e20840d494cb0bce2d720d4c5e7172d01f613783af27f6081c1c191bb184e468c40a829d00fa08d48c38bb30352010415982ef047e06fc051809b236e0d7410383af05da0bec130806f02f2173c26084b11aaa2e6c65084551a850bb626084b11aaa2a3c5858cc71aa506fe13783af070646ec1038235230e06a461393fb00820acc11f82ef0dae01f440a81bf05da12bc25b8c9315fe359c68d42ed85da129c5818d311ace3262176cd551942359c58541bf875e05ec0df423580fa) (ReplayFast.packedGroup 6 0x8e1f082ef0046062a177c3e1048e06340a5838f0622008c0b887e880470634123817100460f6c177818302960e3c3f283118f4a0ee48dd402382e2008c0bf82ef9282274a011c1990036008c0ce82ef077225da177c18d02e218c40c6817105020f841ea418d848e0a4c0c689d285cb052c1c791ba831b09b40b88247031a0b941c787050f4a052c8dd83b905de1f543d2814b071e46ec1cb8375079621548c68705014624bc258831109722622188c63b124d0bbe4cb8967127a26ec05a832b056616ec3ea8a3285cb091c14981710f6906365238247031a0a4c4e9418d82e209b40c6899712ce0b942708a3285cb250449e80b5066e35e20c6c171048e0a4c1368013003606344a0828101460204172859b2a8e1d240ad88d312c20d0c14b42e5924a2e344c4418d848e0a4c0c5824708aa028c136955510ae464c42a88e506ea091c3848215031a0b944c489ed129e23cc2c995751136245431c86410e6a1854370918526590b9625c8a2c852f06640cb87310579091e1f08297115205c4a26826d048e0a5c17283950f76246c2dd84b10da2262a14bc297048e05c41778310872b18a41e58855231a23942b08bad0cd22472188c6050bfe17dc303896d13022104a3b87d513050bbe14b824702e20b5451989cb06fe24ba16ac7d513260bbc4eb893d1496513416a42ef862218a48608855231a158473e8b8d124d091e12382ef07c20a5c4b689871396270c73e87d513b50c464ed8e7d13850bbe12382eb87c222a2123c8d902e20f1c1368941131a485442a883d12f2080c1cd802507860a5c00d8021018a280c1778e7d146a0efc3828495048e0e5436b82eb062245ca4a0c17d05010f1e1e3817d1465246e49083c3052e05c4a268941124e12c43ea892e908325a45c6891a85d71e7c0b8944d04da06744ba89711332250490a8203016a215442082eb137925c600d8199004606744b8897786320c5c3c6812092e321bc4b8492f931a24bc50185c30da125d60be897391b228b24b8d44d0796215417289711422262c4d8892712e61e7c10182ea92e351341e58855231a48bc25887d5125d25ae2e180b72321255e0dc8926929312c44aa4945871214924a1c69f0b360e7c31c49398996154429c48438b8e210a3fcc3bb030d1e760cc819713ca1e743fc49338b5e1ee2496c2a728b118ce3199418923f0e4cab540118022003409242db873a567c16d959c922b16e41cf833727010b36166948a921f40bc0958f8692170ed41b082a9055d09661dc8258908f09c4423479d84da1e72482c36f175109d61ac892c817709d405d48fd8652568247dc003283d23de001934885d3067417444178aa2105a338c5cf0ce106a61de81a887bb00441ee48f5875a2b92478c5a1172923762d7959486b7188c94f42d186b60b421f7c49307dd23561ab8956918b0664aaf48c18d723f0a45ec0031c9922ee0018da68743000c73142cb800639420aec2cb02ba0402175c3a105d522d61da94e08bfb19742fe489986ce3042435c38b1a9d211e1cd946285fb0d64ab3424f85fa093a3aac6211ba11b3e001909085a30da4168469785521a5a347c4b109822e6a22fc39d16750d8e2c98bba85db133c28242e7917a1752053c68f0336067413680a705ce0e14ab0869900520bb41eb818685db0bb4051845f131206041b1445f830228b413b884686c712e44c642ed85da265c3aa827b147d0bb613683852ac21a645d288fb0eaa09ec48542e7814e274c13c8992830f1e8ca2040a7814e1a3c173815313a6066456081870eaa1e949b742e782e21a3c30285ff0332006c13682e71582061c22f87a50dfa49f40bd875485cf029c34786050bee06640cd801b004209b447f838f2ac2028c367872104ca098c1dd80c2814f1a3c17380a702e2243c1c78323066606740cb89a92a1a03e416b40a785ce0c8c1e180130336065c010826d02a6029c1b1918705da394c4354363866626a2053c197014d0b9e1e1819705ce054c44c80a787220d8c053489985ce054c1e187b58502062a173c6050bee06640cd826d02e2243c1c7956101461b3c173872104c50b9e13686050bee05c4487838f2ac2028c36782e70d320ed41dd88990f6a0dd45214899927a249448f86670b36514c42b487b877a0db2435c28b147d1ed60cc94970f6a215c4fc8a4b2326166ca37468f84da1c1c34747b58f6a525a3dec5ff0bee19f23cec199032e19664f281d503d63d922c0c79d0e0d0f562c087bd130d0b9e0cc819b05cd0f061c8836285df263405c8a0285cb0b9405c80b712390b964c580b5124d061e1d7828d0f3905c632c87a302e20e4417291bb030e0f843ce42e587ae21ac1dd83b7072e0bbc17286590fd50bbe17782e502e20e44361956104da291c4c983c111e21ffc25889c312aa379c4d843c1a2f6282a177c65913660b9451a8025134e272c1b7898d064a09e41e2885511ca2372172c17107221c1432c82e5076621ea172c17107221c1443541718cb2004c01080a502c20bbc1ea81710e0a06220b8c8c50cb205c44bc8a03131a39f451a41718026008405282ef07aa22a40098021014a0bbc1ea868f072e196444c817111e21ffc56688c082e316e445a80130042029417783d50d1e50dc3b98171076e12c4493898b0da20dc44b9417183320f04505817122f60d041728984916b)) (q (ReplayFast.packedGroup 6 0x4fe48089c713820ffc09f80a30a12160c4b78749248a0dfc3d746058b1e1b441e187e1030218144868a5b0db2240a2c7c6d10bbe04bc095812d0d9e0f7c097812b025a042c08380e313aa1e7c2ef814907d20f9c1ba949710aa215c472856f0daa163c2cd879d0f160f8c1f286ef07fe04fc48491571f2a133c3dac099013e019c009479da31a28842f389fc8f1727ec4f58843286d1c1e1ba94968da31e7c2ef814907d20f9c2cf83810ade2134406885511ae206c49881b71cea1ec491e80e30e921b44382810b025a525c4e3919513911c16657816b073a2772368c0e30da232bc4d686a7137d1b46097812b025a0f7c367c3e307ca44dc89784651f0d1ad635a85c314190676145819c8d6b1f543ec86b513a212cc4e246b58faa1ad405b8a0c8d6b464451e469f8d3e12ac25989f08d3f279c25d8a048d27170c2e28a168c0b24043ec89168bd31d2491b457f87d20f94085851889df173c9ac414580f20cd40a24235870649ba115c22b017202d4585422b986602dc56d42138bd220da0e4c3b705420e2c0a585ad01f205f40bd82350c0a08ac59492a729c6027404b801309de01ac0e481790afe084a277c3b705422ca4a71832109de1e64109cbdf04261d943ae801a89df0a8427786928c0b05f40bd838b054203e427785ad076e052c64b879917be205410987650eba006c34986050fcd1a4e3c587e68cdb1d24ac546698ca6006a318c1bd02f108d60be8025046a18a60bd86098962332a303c0f90716092411382d6842702341db82a105be010411388c9043217f428592a70be215ec0098213017e05e2302d17301223ed22ffd45d05bd08d60be82350bfe0e2c0be80f902960cdc1ba83b7054200941a288571072464c44d84b10e92506c16f819f0d9e0804113821d17d117fe07c82a1071605f42778025048f12c46ab422b854203e41c586050432010416f809d02e613bc0bd817d0b5a052c2ff822b04263ed434a824711a118161c582a101f213bc0bd817d029602342ffc5250fcd13be642876328a1091e1c5817b02fa03e42d682a109de43646428247018a127465e45fd854250cc16f41bb873e1e841018371037517de1038351054e08dc02080128b0316b4013850a8ad30c1c184946c8ac30f9c1f4884c83fb0dbc07281fd02a91386a74919c88ab1ad400d40ad8a96398405688e10ad2224420d43fd86520cb462d43d598f235943a88d8887a71454288906a879f009462f43cd82763cca1e3c20704d50e5e1ac91bc81eb239407a419d8d3e06721cac05f12a648c21bbd06b20ee144483640158e6a3f42003c00700290c7e003866c8603001c5c54077800e01da17dc00721910b5600383fc856f001c1e74241800e0dda11fc0072ad108ee00391ac845f001c18f4219800e0c020e6c0070bf902460038090837b001c17d419b800e0ada0ccc0070481065e003823e82e3001c11d4103800e08ba06ac0070431029e00381cc804f001c0de4023800e22fa010c0070205006e00380d48027009c003c171032e029c0cc80230026006c040825f0f7a25cc3ed80210bfe05c41cb8197014e066401180130036020412f93010336001c1a1918707290086009801b02e202044b985ff072e065c05381990046097c980819b000e0d0c8c387bd16860f1c010817d064e0ed416a897e878f0e5c0038340872f17fc2fb8023033205c40cb88830cfa1cac009801b072e02043ce439782e2008c0cd8197066e0cd44e989a9230e1c1a1cac01300420292003c171004617fc3838385072a55849808006872b008c1e98580865707740f48f50862304bc09d905e85df04bc09c8f4285d7171c8f142e58752466a0b8c17105ca0bac4a389411292256a175c19700461c1c1c2819b046e1a64172860912ce2e940bd88f885cb05c44b3891905ca251c1ce8375014e0f2c42a918d245e2552172c9670046066c0cb8707070a08dc34c82e5174a23e2172c0230e0e060405188508567434c159910103b23ea2159c1f303b63db214bc69324290a0691e918f230109be8598f8d03b243c2123c7e712f60d020cec59b0c71008e17282b302e209bc4a08a0b004612c451a40238026006c0118247010205c44a083bb05020a44136819903360674aaa839f0b82215447294370f8612c43b986d712b60094135816f052e0c8419d426f85020b941ba82b3004609b40cc819b0036008431480c3079621548c6856104de249c93983b512ae26c2137c28106ea09b4159862907962154472918d0046091c14880130036170491787c312321b5c137808106820a5a172c023048e0a4415989db13860a3c4b68947050209b40cc819b05d623fc76d880d231a179c49083bb00f20b941e642eb8046091c14882eb1396270c4a381990026006c0cb802102fa030c4908081016e01e47918f2503b61cc479642e581621ca413542b38046091c3ea82910316066c0cc8023048e0ef4010801b0e621e941488013032e0c9c0408343057a2582140c1711485091e1f0824702e21fb2123c3e102e21f9401187a5077a42e41f0817105ca0a044e9418d816e170c159402387c205c40c687e504da05c4123818d00460bbc18883e1139e12cc4e14311928221bc1888997127a26ec05a918102122162188c94110de0dd41e5885723260a040518a3b1dd627d2177c24707c24c44382838f0315) (q (ReplayFast.packedGroup 6 0x1c4a422c6150eaf1d5c463888e8e0f1e9c90d434d8faa35142598d7a81eb1fa407a87b3010a22fc1e1834d03060a3c45f88d9040e052c1c78b13108a2154383884b10de36043828c74908b4634917889b1a8e0ed4422434d91b2217c1a648d9873e0e7458a48d39146223a45fc7d510be0d3434fc39d16250d361ba83cb10aa215c8c69193069a3bac689922f16010d366a1922f162103d63f487b301ea05f434f8285069a2e5a34fc7d5154a1a7c440c39f1b011a7e1ba83cb29ce215a07ac7b3010a05f43f488bf10be1a7c440839f2aaa4b2c42a8d1f01ea344a45fc17d10be1e940a68207154a167ca2288bf0732232c1a28857101e53fc63189451929232e437881518e922fe9658d2090bf0a2c1428ba68d3f2a1c5518943154d021634f87e90f66217c61f88bf0faa232c13c90c1052e21540428b14917f22fc61f48b39166223245fc7d502fa430442a885711ca203c45f822311a6218c6a2917b095a3412469cd6122f634da45fcaa722f62a2a42fc7e906ea1ecc42f88bf187a30bc8d28ad69197351c5c68b06917f217c13c8d45052e2c4a42fc85f187d22a669b88011ac1217e0be8aa52182215c407859f2ac51a7e3f487b30d3e217a002c0051d852236002888c911f001444747ef800a1fba34fc8a906ea1a7c6128d13073609e41e5885511ca45ec3ea8d228d3f1a7c61f48a9917e30fc8608855231a2c4c05a87d5115122fe45f817d09562a2a437c32d194d217e3f487b310be21bc6bd88cb06ea0a2c1e5885723263bac69048cb873a0e6c56b485f90be1bec690486f90de05f4551486f90de0dd414583cb10ae464c77588bf82fa2a1a437c39b02fa29a242fcd1f0d3e30f23f4c7b310be334c3f087e890b32fdc2f38be48fd31ecc43788591af61f640bf8ed3117e1fa456548bf9626331c6c047e99da61fa40648bf690b321bc3d9817f018e1f643818b2f16262164454881b07be177c4078ff9200a04ec49848a9975a310491d8d469137226ca9485e71939226e6548eff1a8d22066be86fb1a4521be3d987e115461ecc4408a4d15160324437488182fe1eca437c7d9154d1bfe1dd814d0d8a0e24103828f1d6e309c46a80a1032e4fec37f48638aae03b242fc7b30302334a42cc0b5016e30ba428c4750cb64a0a426c2a70379210e19b833316a9210600182de907b0e6c25b47e98fd22a2a41bc27d21dd209e5fa8ed31af520161ff855d2aed1fa66a18ed317c9139627287b08f7b0a8471347bb896213046a147b39aee12c46a247af833217da3c0c0db0f011e761a1831c8f17036c146894d04ea1e0603781248e0b081c1da8815268a309c46a81c503311bbe0b381848dab100ca3c46d18cb61b421dfc31f077d1b468f184350d9f01b424a45e5a2e6132c2e884950bca14e235ac78d03511a7e1cd92fc86930ccc1a446938b9e05c40bc457fab3e15fc42a45eb9c1a17aa345c099013e004a333c6230c42247a302c3750b26209c44d45ad8fba0622283c4cb0b5a141c3b18c8501f2499c28545eba5a2247a1dfc5cd09960efc0b8917302f252a42f2c53f0aa60592283c5b309961d8c07c85530a0d163e0d487ec81df134c08980ef278915fe14d8cd8800b00142588a0c800b0014517456fa8ae128c5d64561a326203c4988863233915162e3893889d31d8c8db44e18086217a002c00513c212b450643e9800216321f3c42d085e17bc006841087cb104447843e38cb60b820a4c40f081a00349e5400985164b2a002c005001205241f283e3125212cc3ed893487c70014004814907ca05f43ed83e287cb24fc0be891287c724342598902829300240a48a450fa229220a4c009148a05241b987db147a0a2c4008a0c801300242bf85570a820f9450e4009800a15841f381490b3e13842e38009000a0f8c1f4893b1492287407382231022203c440885709d21d444d583bf2182199c4ca89b90f1a46641508e010236097419044e1800a158451483e7143a15141f243e7801203b44fb84ab0d3e1f5450b40ed89c21d2482686991749002600480050ac216f41f34009945200242b7857f028e054c50e80ed0b8228322bfc0050ac115be002859f0b2e241c0be892a80130014004859f0ac100260a480050012158649d817d12210026004839f06ea185c431887e829305243ec89d489cb1d243d9869920990f962cf83e307d2039c2728e1a829305240bf8005127505261f2800513b2277449189c5029217041f3c59f07d20f9c3cf81470ade20346e643e58fbe27520a4c17d120104fe8c1801a800b00143ed8a0d096628f2076c79f07d20f9c2b7880d1c362442002ca450d6a1a4c35a800503021b444884005800a056c34540058d6a1b443cf814907d20f9c00289dd075603b4426881b0bce2712076c9010b4e177c2cd85971382271c09f86ef11ae523c4e440058d6a00142ef816707ca03b40c143e5873a1e7c0a483e907ce15bc426885510361c1c1f2816a81db165c50e859b0b4e0e7435a80050bbe03b4410816b1bc2041c1f2870710aa23943c586ef245e27fa1f2c3e307ca04d4098903d2072119479b40ed90ba1c1c004c33712c50016368879f0bbe05242f58009000a0fa42f283e701c6163c3028705103620748c6882123261b542b087fb10aa23bc2cd813f06ea0e7433386df109604ec076857f100a232c3c094371491) (ReplayFast.packedGroup 6 0x1e4e3c9853a91ff244c61a80b715b91ebe7e48feb03b63f723a2c3ad0e0d0ba60e187af13460db20dfc84311fe0ba42e987450a0202841468207070a08dc1ef891900fa24f40df825d1cb2422a0dfc84311fe0ba414682070ba61d1428080a3070a08dc1ef891900fa061405f893d15821c9485f895d037d24f610393c30fc524d60e2893492070a34103838512051d1647f82e90ba6173449e874523321e341ef894905851d1649e85d3058623fc1c285d3295e0ba410383af051a0f7c03e87450fae1734a84894f02de509c2e687c704ba14fc29c886308d2119c4a9c95d0d1d253e1d7828d040e05e408c8ad89293380408d894384ba0c7249ec8ff0fae45fa280c6c50a0120ae014869910551ebe15481c50f5d24260e1894c917f02e455f44478f4a111a1d8c28904ee312a174c94311fe031c97683b10b9e410c9fe8929070a0f841ef920902f606fc49e895d0962249c3eb87dd0e4a19e433b808b250a0314460806d0036134429b853f0a82154c3b982e926a22a7445f89092b2630d249ec3df28063f2c80c893c928f1094327853a8ae315c4969494391fe174c48c884292834d0485f82dc927f11f423b862524a524f61ef83e108f21ab40fd493b89a2123a342c5f30d0924e625884bd16f524d63c7831c8f2713443c9492f899600e44958082925b196c8fe4039807a00e4282492b80c6019c9ac469789a21a5a0e9c1d30a6d24a625e84329233028448c4927896213046a84925813a056c491c1151259246604d80a312311a5e3c38696921331b44848a9492434ad437489209207240c11b42138426427486f81db22412486998811e923f1e9c35c88d4923b00f4ac143cda9fa53ac09e83cc923705bc0c24919830a0f5c349476f80f2097c4f4876f1ea1245e813910d025a418a48ac2f726711d162c2874506d9244e05c80b516190aee14f80e5057523e623a803d08f921be43782648ae715cc777411d823a045447c49118cb6193c23e48818eca2202486c5af04811ff63fe90c089c748dc27185f49213356c6c38d3e8d6b173435a49078b2a164453d47f9840e1fe2481c041250924060a78b0891ff2234a7648f98136004a43dc7a5040e21ea47bc4c1097a496a465c69128090ff646583fd190d23ce2a58c3891d712c442c4835906a2c3a470c28b04f2312a465c3fd1195236608e81150025232e1998c52918f316c670875119a11b2e15083208d731b2c35c801a88f73964356847a917f50eca7b84d10a7d22e61428277183522ce25e84b119f518c61dd8630815b03a405648a9898212c46aa45038d5a4f7c281489f89623562447c02f0b192236051884291031024ad1486f91ee1cca431d1f502ca472a42fc2a7062d027604b809c90b3152c69d4843896212e468c4841896231aa41ac75115c5209e2e987e903091a9625b80850fba1f7c3524801832e09923f4c4b703021eca3ddd4f11aed1a963dd86a51ae912de04287b30fb612da3b8c1c50ee112de6bd84b719a6209c1458aa506e636044008d448d6f4e64111466587fe155c23b44b799a60a2c35b88270cca236405184b68ccb35ec669828b106a209c3f48a871a26199469147e9954a0dcc6c0839f0fd120d63d98827106a344c69180c923b920d62558d44904f02143e887b28fd30a2c400800915151c4e3c082608d6f05f43d944b7896e2fd21e0d1b70782010437f93de8a7b09e429e409d813a004a352c4b31a811a7e24a80990431050e03c833502851a6e36486b70035166e2cd8b3105062e9a2cdc28904fa2fca1a6c61506990be617c88ea8af3136c942434d91664cb2042c0851afd067604382bc81eb17141ce819d0b360dd431c8d6307961a9434d8855231a23942f3943728ae190439a81fe810b02143f487b30af203d446c834d04fe12de3898acc869b2fdc25b8855231a0d3207ac3750d3e09fc07a871390aa4634589839d0e251ef62ab904c8e272c4c9178d448d3f1f541ba8acb17e60e7414583cb10aa46349178be48af31ecc04287e90af22fd40be869f04fe55546c045798faa05f42bc469f90ae203c76d8aa48af3209c55244b7aaaa09fc1428b30869b216456541ff8dda22e444640f58d3e0f2a042c7b30fd2021407a834d01460f0c25b818301460dd40a681ff0dae2a942bc826d05160a1438986c511aa36042f68b970b82232c9cd471386ea350c6be839f0b8217b43e1939b18e623a419183890f7915e62cf814d288a15e437f8c6718ee0e7c2e0896483ff05341da80a3040e0dd41e181ff0b3e1c4c14786ff2116099c42180cb068620d41428b550bda2eaa41ad44522262894885471390be15e6440859f288a0dd41e58d6310ae1d2440782231262038c2bc8c730712205415088408af30dd4454886300022054633880118ed07fe5538a8b14b20a1403c83370af22d1c551885b051e422c41a91cb0cc607fa25bc7e901ea028c1e18183111e1b5c3f487b3010a03d41a6886f01460dd4389828b118e1bfc44f859f096e319c63b88bf18a1227e5538a8b117e29d2389c7b3010a03d444786d70fd20d3443780a306ea0f2c42a88e50e261bfc470859f096e319c44f8c7691c32a9c44f8a8a918f350c6528d7d117f0cb444dc5c12735223e3f480f501460f0c0c1808501ea0eec1038713051e422c8e58af504cd21be1cf839919511c4e3d987e9069a)))) (q (q (ReplayFast.packedGroup 6 0x141e07c85f4859f16eca4c881b2326210c3ee81bf0ba6542c25884bd0a821ecc26585f526c233e43368bd6858f18a43ee87d70eea0b1a05dc50701760b3a283c5d3030a141c05d84af858e164437284af2a9234fa163c8eb2a1505b62fa82c7246d02ee42185d3030a1ddc3e980bb0b260e9c260822b11d651aa05dc1bf074e16ec05a816d231a224c20d8d6b1a7a02ec5f8480583261fbe2588b0c8f6703e40c2477781f217d447b41d3a3be074a3abc7571a791dd62c985910d5e1d5e5a88d728e73022c009473796a2338a372cd3916a235b2370c5950b222a62357c5930b2234f2354c7770ead18a660581930a16210c2e98185136a1f7456e8c4d0b2618a45e386eb0fae206462746298fba31342c985bb06fe18a460982a106721aa444988d70836562c9498c388d530eb46c287d7189d18a62c988a50746206c2a08913132e23ca2a5c0c91869142e7ed819392ae064c42044498da24fbc8b9434d8b060d3212dc0fb203d064e0c9834b04b50d362d488050a150d2e3eb892685eb1d945fc80a484b71124304419383261124314821d89622a420cac5890d5d064e2588843089226dc0c987dd1995064e6ac84890ba6064c2a386eb0f660d34101837d075216e43d087090b2a51d4139825b101a204c40782f5032a239441d88950f82218410e86410e721b8430c87ef115e1aa439b834a869b2fac2a5854d137e2f8a0c9c3a90e1216549ec95930dc21b941a686eb0b7216542ea88952326203c0a994730ada0e043d8873503250d362ca83a927b21b9437095930eea16e438494731aae064e2dc85950baa22548c993d90f42051c1c082050f62064c1a649b79ab226f44db854b0a8e15344e187630d4a48dc67b49bd9ab2174c4de8a130a96151c2a687b31382270e2608d38938313046a984e319e926f66ac85d3136e152c2a3854d0dd61ecc4de8beb137f138c5eb49b7875216549ec86db136d26f62608bec877f102c20483be8fd70e343f549bb82224a9a4dccad31966385c55146dd8dba35624dbc6e71aa11fae3b186a30fd526d62608c4a889311244abc4b1186911262248840908f13042588a8e88931124446959a8e9b00dc950444988921d342ff895710ba2244423859110d312c469d4847896221642608dfb1aa21f3c6ac474d990a1a6442385ff89622fa22b6cbeb28ea2a4a25ccc0328ea2aca224d59b111a09e41cd85d30ada1ecc2da82470b260dd4224874d246a12c425c86990e921504a789521209a34622b6c27907360f0c0a685d31086173c123879f06ea43043a6885510ae21743a48839112212c44da885910d215b41c58be90406212414e815b0bfd26d626594bb0bea00049f34997a3261392443c88719691f0e55b9475180d1cde39b81950b721f0c20d86e50ead198e1688262835b265c84b866325b206b44ae41e783ce3f1a4d7c9af1ec243540f39094936726b4ac749b184a629da4d7c9af03b607cc7b849afa20607647d649ad889a116422d8f969357011c20849a980e204824d3cf8f206e04ac83a49a5934a269c09d813d1e75269e81f81371f4526968a1903502723e324c8c9911aed268606b926a85df53d4177900d02663cca3ddd3030f750bce2d582f2933f0084351499d96ae0a7c5b0499b86720a84aa8867d295a193c47a499988f215724cbd10f219e425a4cac3df2049264e10791cc93231524683416b82d6463442a959e931b1b1c486498ba6760c824c4c3930b665122152c361054a0aba3e6c55126b11c161c487048caf195c216432584e20c9414f81ba8337066c3e642f387221ee464282f2930f2ecc179498587221b2431187b893070d0c4b783408caf10f432b8981a3ea09924bfc47f0ca211da4bec10d02162b9a443c5470b720e943bf88870ac63772443ce17021a221a1c7c20d0025025e14783b7071e0534103809692f7086431846898b6a1a224bcca2b045d17de1c48bde82830a0c5e740f787be01f2078c0e301ee03c40a081070c610ba6106896e812f025c38386bf0332065caa14097851e081c1db838f029608dc46a809705d20db413080bf0bed221e3bf888692ef552c6434819875620623bdc77b0ead25d64728c1919c645ec6654973874e20623f6cadd0dce2c3235ac6b50fd925c60648d1892db232c4b684868da71a34369496f876a49ba4b6c20f04c525a600182e88d7733340568cc48bfb1e8c0a58393076a0a841b6820d192e16cc0e281c30482029c11786bb0bf9259e18f81a888af115c19a92a892cb0ce403e48d39202004a12dc14704b651a200ac73511a6005234ac695090d06ae3b280fb0355074e0e985348d2b1a541b641fd866607f20fdc3df03f515d62c1857485770de415d467b8a8619ea1cac64b0729181e1b08606846b0eb411a467386e219ca4b1c30d29691bae0df86a480fb0a3403e435f86be1baa002c615000920b6308882c90ff0dcc43f41fb87c207ea36fc39d0dbd15d62ba8b9091330da444c496191aa47b217ac37d05e90c061c4830092b70e6c1cf839d15c10b9e2c9837505cd0a1e1438ece92af0e6c1388acc890b039c62b4211890a0842174c20705d1250e2e691990f1a250a4aac553258d179608d878d0bc9105601e8414807324ac01c8080929f3fa40668f7a8dbb1b746c84949880611e249ecd5118961b9c6c84919a53a5202489c54d1845) (ReplayFast.packedGroup 6 0xad404f868f039a23344ae81ab03f50ad616b956e839b08d42e9802d031206141ef868f0abe027c15a938d039a52b416bc15b09490ad62e9802d00ef061415680bb03120f7c1de807704c108d601685d3046a0622126c06f12c647bc93d423587c2093412782ad0176174c07f814b013e00b490e8235054b0ebc1c18339255a0e3c4b74235813e233415293a50bde194c0d88234854b027c46682ad01760ebc1ef82a500ee098a152c82f12a5093e01690c6849b174c3f182ad01760ebc1c1824d12661b1c15283df14c909362e9802d049a0a8419c886b030909361ef85d30fc61d6c3b082ad01760ebc0168185013e06c4044824d24a608d403b9540849b44ac13281c705a108d60fd868e842f0a844b7800305b1083e222916284133e9c7a485171f350726795894e83574e749d2417385a2509a09fc26504c21934168412583d615da077c38f15b100b60168842814f2bd4a95408995b201de1b0886a805b249c15680bb0ba600b403b8291011207240c540898ba600b449382ad017601dc14881250ba21ca437f80890a1e0d040c583bb0716027c124860727ba06f4318878104d501de01680a70392174c0c5802d014e26ec0e482a1124e0ab405d86ff0112143c1dd814d07060f7c64b87cb01de01dc10f81bc81df0e0c15082ad017603bc0008235041a087c0094077854201dc93d8013090651fc3908f4e80ef0a840d582170eba006c0e28076824b1fac3f340ef87fe16fca3c40a7805a249c044850f055a02ec1dd85d3014e05ec07787990682026405f86070cd9029e2e9818b005a16a449382ad01761bfc044850f07760e0c3eb83df0f2a4f7492080a7017e06f407d840b035604948f380370b0651e424e95210e5604fa092c50f0ba615740b9872b024905ce28785d30aba150415680bb032e0f7c3ee85b50e661a6406a817323c211e44a08749041237ac2ea859309622a4a104c895101e464c92788870f8505ce2a0850f0f2a0f7c1c185b50cc2098c2348361039a52541b187490baa225440791930f5a12e2053c79524820f7c15680bb0ba6029c2ae808702e6548409f417387061c94895826506c2083c3299551003504feaa98938814f16a41ff807723c2029c23c872b0cf2049633b813e814f019485f8ad926822dfa03bc26504c2065c10682f4805b249c15680bb0776174c01680bd017e01dc148824d0f3219b40c54077855a02ec01680bf017a022428785d3124e0eec0a6816f0a160e2c04f822f02f606f41b580e10f32325c2c183270dca095c03b86cb014e1f9c15a86bd0e661894a9340a78f9e1b0435193bf0e6501de15680bb005a02fc05e850b013e05ec493838b06d608bc37f8506805b142c044850f29e20ab405d89270ba60b5c39787290e620a4404c809f0716143c2ac86ff077608e4092849502f21f9c2b886a30d5617ac46480a7086e05cc1a0824f05c646fc03b8911001600b45ce8209072a076c8b14209a1ee3f8487e90ff25ee527417f417382b621ac5bf820906d50496394873105221bfc1dd817304320d0409287cf035226c497d826b23b20d84a4a412586821f9c3ca86a30d561d8405381b12a3e049460a958085af0ab405d80890a1e174c49380ef8132027c1c586ff077605ec07784950fce1a8c3b0875b032e099c132836105a217f40e38341045e49ea077c17b0f32026404f85b107160eec0a68173043203bc64b86e504ca01bc117801301ba16341f7873310de4bd416b46e58dee1bd4390890d0fcd142e49382ad01761bfc04485b50a1e53c42e9818b0fba2a742ea84b10a1519b604f8326895f053466d43bf8122133485d957b012103ceaa8956e81df0d84389408981de249c1678843077e0ab405d8089017a02fc07980ef124e06fc0bd87d702de4a9c0de84af0a8212f425888b317ae284c541408990860efc2d480ef124e0ab405d81bf0706173c14883bb029a0f7c0448001119e120c34980fb0816476c3b2875d032e44ac1b090d8877f03bc0df817b124e1f5c25888eb0fba2a7428585d50b7235620e6c3df12ba07ec9a188c908f105b6265814d0b52111c24083be81e7154c2fa84af01e5022626583bb1fde044c08c85cf029a154c0b69237095e220464b875d0036073404440f381e6004a300c7930a6d142e44a880f1a762a447048be88a0f0d0493d44ff80e21122077c2ad0176174c25b884301de062a257c4cb151103be1dd80ef013e06f404c8692820b252c7a440bb8176142c31481931086151c1c1850f0fde0e9c08589730ac6164c2ca81050ee618041d682a1067213fc52b88f528360b5c5a9806f0006048400f814f06ba12bc3b18ab3014619b2257c33905420e0c28387d30fba12ba283ca9d0146141a300c7ef12e6164c30087dd0fae221c6c9460192e6164c42186e50eea1f4c3bb84e90c011dde1d38de1104223bc4b985950a1e26e455a47758982363a372c3a71bc2208447789730b22164c6b787d31ad254c46b8466d86720a841244601813e03e41c1876311ba0f7c2b6c1b105b9141ea1d8601114d09169c9824489ff038c1d385b50a1e25cc085856309fe04141918773270e4a6490c42cf8fba021205dc193104e02ec40242c789c633da05dc50b0c52064c05d81930c521f5c16388430fba06fc2dd94991036203c1678593097a15b45a88d110a0e1f0a2b6c56d19f2)) (q (ReplayFast.packedGroup 6 0x3c42a085470a9a1fa40dd8ccb06de187442b91931aae33dc2c984e48377040c67b40f18406043c0c980f1096216e430483391aad03c60b98195040612c442183a90b72043c0c9814d0f460e4c04f86a301e21fa437585cf0996040c4678481090600840b8860906de187413c923510aa159c47287c1097a1dcc5eb94a90a7e0c9427d842b1912248c34540f1908606541c986c102e6080c25883a90b721e84087819311fa06ec25e85d50ace332c67b8ca30c3a028c92283b710ae03c45f441bb913a1ffc30e8cca82e712c442c8203096216e4087819302e61abc12285d482e7065410184b1108616e40878193055a05343d183930d461d2499181730fd21bac126841b0baa2fa46628567064a0ccc64d81bb076e380414e82c0849b043c0c98203096205cc375889d0ffe1874126417382e634ea139d1fb0e650916449889d11ca1ffc8bd861d0d7506fe27188b2832b02ec596417381d20652087c7ef218e255c08786eb0fd218ec40d9193108605cc0df820316a212f412285930bfe562c2f48cf6848b080c5a88d56840702ec44f41438176364a087c88d000a05cc122810f18fe164c193410f8c7609140878b51097a20743fd880b103e20fc05a83a70b76151c4b9810b0ac6164c28c81430406300a122c0bb12e6164c6c9420384e6080c12241bf82e606fc2588c2d0c5202b461b41bf82e612c40df837b0b262164a85437b81761d5a0dfc63b231a224c0df41ff8c8207fa0b9c17306f510ce1f08c4286f71fbc1bd8c4b08660dec2a5443386f602ec627437b86f612c4aa48d5086f722a405dc005017621021a5c8d90a7106fe2dd841a832b164433d84c70a86139a0b6ca91186a165441e40bb81761f3c49340f1a88e0a740ca40bb8866091c056844701e20d2c2e9816d01761ad4434884302da129419985d10b26052c3d285d30996233c241845f0aa614ac24a80bf093a1d2435081c682db02b425288430b62052c43481bf066617441bd859310860ab43d285e5119e121424183c902da215c8c987b10e9247dc8ed40f1888e174412380ad06f6164c219884306961e942e984b70b6a151c3448893112a225c44e88852326202c3ff87b10e9212941998339068a12e405d877301e209fc0518bee81e316c40a580f1069a163426284cf0a36041c04f8630897309fc0518bc6894b0d2c304449d899605b42c0445f829a17343d288cf02da42c422f91e6890b0e6ca82445f81c61d24302444786963f6a219c34b29d90fbe153897a87bb380408d83df12850efe5a9884e874720444058144872b042c7de438f80c604821c1c28f23950cc61b78331050a0f121bfc8cb0b190dae1a8958686c70d7c24242e985d2338a1afc0e501d229ea19cc33307360b9a193c00510322b8a18fc73719950bfe36182f2846b1dfc11a42fd876a518217cc38313350bd61b0898685d3143c4bb42b5851e0ad216cd4f10f750b5e0a687f884e318a460441bb84e206ea15ac35706bd0a9603581c884b331ac7308d3a840b0814a7d424fa31a23942b7424d9996306473e8bce849312c469f423f85a2135a11ac2f91c2d06562c58194840b463c22f40ff8b9a06a437b87330cf203fa0e6c5d509821b820e4d34325e6194c23e41ab80d2444207bc15105d102ee2e8858e805b1c9c1354005805a174c0c48005055a03dc05d4005800a210a0b9c5d30b5903e61da81c30d9501de0e286ca800b05cc12780050a8e15343f488eb01f217d42194005849e06ac2c98077055a02ec14880050b76175444988952326072419c8cd90fae3014ac5874902b61a9a0e4c1ab000a164c1d181c78962328a002c24f000a0a8419c824900ee1f5c0168b2100ee0ab405d8291000a0ce4150824f013e052c0d58593070600b42e985b90baa22548c98acf2b161d24353821707ba0da41068013054a50f446c93f30ab20722002c077005a071c00284d90356164c156802d0b72175444a9193159e24dc577837f2b160e941028b0d27b2377430a869d0dc61aa2002c077005a00140e3c7d7164100160d5859300ee0ab405d84890e1200b411c85b90baa22548c98b0f159e24dc577837f2b160e9410293d91bba1a743208005116e12c437641ab80ee1f7412341738ba600b40c4407780ee210a092c23f0a4e11fa07fc3bd0f8e1e0c0b940f38bde17c44c640a7a3061bf2044cb9d177a03245624077855a02ec03b85d3005a0624a57818501f203fc1c183af07be0f8404487e3014e181c72183bf0eca10241a682dd0c5a549a053c5a90996173422393e709021d943ae831f01221e12044c09f01f21d8c46e856c80ef00b42e993110ba600b40c2809f03120e0c1ef94af046a0ab405d808911d601da044c2a10a4a49ec106825912f101de0d585d3005a061404f818907be1a3c03b88cd2aa64e2c0534077805a08d42e9818907be06ac07986a50d1e048c0c2809f055a02ec1de808900ee4d0c9c681c72aa64e2c33e955725f604941044077805a08d42e9807681e7174c0168185013e06241ef8383055a02ec1de85cd0d1e03cc466955304164e2c9d2952a81e7093404f809901e60732126c0870d06554a079c5cd077a4d0c126938d011214ecaa981c70f8e0bf407941cd8b9a0ef413282610f8e0d8493d80f3045e554c213952f0a7506ae11a82ad01760ef42e9802d030a06241ef85590b9a) (q (ReplayFast.packedGroup 6 0x41240998f54827b04d409e8f3e8ddb413c85681311eb11bae375907b226e04c47cd46eb8dd641ac0998f848dd704d409e8f468557154420b82ab26b1023604680128aff039c2bf46e586e2214c1e446c787aa445222ac6c708a91b8e371912f08b244c2371c44d089e4502370c67d12fe1a0a18fcaf7063e30620f9c33719b9079e0f38f2d1fc607647e941e783ce3c940ed8f2283cf07cc0f346d78d86110c7cf46c3841e11642208f9c841f117422d820e8d7745240ed90f08d5f2aec59e8b6b16a22dda347c68f16e51aae365879c87a70b7c150834087730f4c89f419b8772066a354c5110a26420a353d0f303b612f233ac5a51309096e33a844f13e5069e1c481a704b50cbe19b832f190d1a864be810916011a3e19b832d16c91a2698d807128f119ee61a86d9189d19d633a845108723e7233acf97088a4562336c2bd16e50086010801a8cc30e7ca7c464184324a2c009460792ee0ba466a45bd86ea0e7c2de8337050a1374116939b10fe181ca2f43a381ca0e8c498463b8ac606842b84355838e05ec2954139874e163209bc139202641c409b8f4c827304e4819812b1f1504e6098812d1e71041609c8105027a04ec79841399e8a41b409c900e814f47e405341b382160434576402987c200a434c836706aa052c0a683af1dae06143f087d90b76003403582630c76471c03e81b28c77052cabc45bb93460d9c1aa80290d325372138c54d0b7620dc138462d8a9a02e428545258956131a28dc5250956142a27dd2970a3612ac27d4629870a0a4ca80461f85ce0ccc30ec0250ae1185638d87150e3a45d2304c471007a104a03bc3b50f1e01da303c6870e6a18543bd4005800a2a5a302c005132117fe0028c308bfb00144ce43d5800a0f521e7c005079d1236002848c8bd3001433a45e5800a32c22eac005131d174e00287468b7700145e245b9800a36222dbc005155916d60028d148b5b0014693454f800a153a2cac0051919164e0028cfc8b2300146b2458f800a34022c0c005197115fe0028c6e8aef001462c4571800a31e22b7c00518f515b60028bfc8acf00145f34563800a2fea2afc00516ad15360028b448a9700145994547800a2dba2a1c005176114fe0028a708a5700145554527800a2e7a292c005171d130e00284c28a3700146a44519800a327a285c005173114260028a6a8a0f001462244fb800a3492273c0051b0513960028c68898f00146a544c5800a342224ec00519e512160028d0686fb0df40aa445f88be121424e81db20de144c89c44c183e2079484a44bda20643540eb914a897338f477e85131dd912c62ab8508894b4a0c2138474893b43a4289905a890b45040ed90ea88bf42b482290aa860b0e7c182416d8d321afc014816c888f14dc9cb853886971e341a5442b8f1248b220dc19707530b4413343a78f4e1ea400d437b8c4e19f212cc0051b15050e1ce83cb10aa215c8c6919329f609646ab41418286050466e408f89fa023c05443398672116c22c8fac86733e9422e916e864f0014a154325936626b422e845122b50b9e0028cd6859b03347f242c7800a2f34a618c58855b001446f424d85c22602124c0051791057e002815e848f3dd42289108843b033c0688f28843700145d74203906a2c7a0e3c005162d06fe0028cac8327165cace417395e212ac5794143851609fc60040f1873e15fa012c005004902b610d8005800a02b442040bb92a20652056c0bb015a03c44218547010a23ac12384e3125103c6078821c8177064c3ee89268043008480540ad815a071c0b985950286080c05d82cd010a06fc42141438b2a050c101c5b9040505ce12680f1096205ca0e3c1c70b7209240c987dd01e2211a126c0bb01e22ad20e6c7a3032a0612056c0f1039a2a7405685b90baa2254407948b01e22a6c0e680f1015a187c5594195829a0ed4103838506da028404d82a7037a242400940ad839a02b405d82490b6e06546ad40ad81e202ec54f80ad156d07360e385b901e2174c12491a1039909262ca8203911217520e6c1c70b7203c412489070fba080c0e64249838e16e42ea8203912e202c0788a9b01e203a40a28a5e838f02ec0c987dd1151064ea7680f181e2001442040f19086064c19982ad049a026410185b9073e187442a885710ba23948c98891286e1dcc078859305ce547434485410e921fa4a5484cb0232009c9b040f181e2091a0cac0ad049103c60788843032a028c0c9836f06660f0c00285d31312080c2dc861d2736215436b88e50d5650dc3b982ad013e06ec0e387e9020609341dd80990b9e1a4c0b882c1017e520c19e808323ea47ec15e8938838f210c0ca80f10326080c2dc833306de4e6c36b86ab055a06ec04f861d10aa2394a1b87730786174c47e81890132071c160c3bb043207148df884d06410ab60c982030b72187442e8891083621a2126c8c3032506560c983c3032909161458bb883770e4c4cf419381e2210c49386090522028c00292ab0bfe12c45ce83df106d05b610383b50e0e065c1478207076a1c1c1c181c512d2066411b410f851e1c12078c957096203c449387dd02da043c2a380850a9a210c4758a91058e355a087c16d021e080c258819302e716e454882cd28e61bac5f4416d821e05ec078c4b1021e064c078816d199503c60ca82030962210c087819302e6) (ReplayFast.packedGroup 6 0xd0c7c3406b810e0822010c3930d461d7c04f8759029a01ac0ba8021011603140cb82c08377491427684fd01ea10bc041842280431d7c3ac80210902071a035c06b0f39040e1c986a30f561c2402b814d0f46380408d85cf0996233c081832d090214340dd89230f1e09a434543c587ae0f641b6436f88ba111489c43318dd611042228f86865b046c70084ef07c652a2143d335278d05661cf884b10aa239419983c30b8a241471481590dbd08b62058170840b0cb41cf83750a3e1374116887f0cc20a1c9cd4159820e1dcc2a284b681eb0f1468783dd197603d4542837302b2342c9ba8cf682b30f7465d80f5150a0dcc24282050fb634342cf815919ed081607a8a85078a343c1ee8cbb073e12141028bdb0c6a167c1b74205840a0f7465d80f5150a0f1468784850fb634341988c23064e33da198c4850fb634341ee8cbb078a343c37f85ed18c1081607a8a85078a343c1ee8cbb073e33b419892ca81eb33dc242849d07ba32ec07a820501462f6a1eec48507ba1f846854159878a343c57e815925fe179a1eec48507ba1f7c68643dd890a0f740bf8afc87bb0f1468784852a92308c2528cc707b912962428bdb1da60f721e2c3c51a1612cc67b449d82fa2bf21eec18115090f3e7b985151e810ece1d98337066a15da1d9c5470666157a002c0050afe14fa07acced01ea12ec68540f5890a03d43ea8d0e81eb33b424280f506df1f6c68640f593be2e3407a8331850a2e12193c7fd22f506d6183806f036a4bca11ac39f0dc9074e20895b3081d06d611a81d3036a4bd4183806f06461bcc32f865d041e0c9c2e7853509960f7c198817d19762a141b784dd19fd0dbe1cc839f19210cc624e85810b2613141e7861b06de4dd402b4327823e037429a85c7090908d604391d725ea40720e9c1b5060e08d42e6806f11b6074c06e811e846b06d42e6830700de10ac97941b5a3c24bd418381b5020e0c8c193833108fa0f741d98fcf064e4bd4198847d07ba0c1c0da81070646323c687817f046a12da1eec30700de2abc18a91731f9d0f163ea84848767163c2ca823509890eae1de944286630c1c9bd4327a5ea0c1c21b8649041d0c3e040808700ce11d20e3c5a9074e006c06a84fd230506561d986ef0ac60e140e3814d0ba20654284830f07ba21ec3c58178832b139c3d286fb0a0e06542d642c7851a0e146c687230c421b0a162c5cf0aa6255491b892d09dd07360e68e00850f1cd4343877d108903c638480f08343142c27281a10acd0a0603693ee836f0a041ea82c7050e1d440c08ab306f206dc406918d0faa0b146c94287858e0f54143818115350b1e463839d05020b1c4258855231a0c9a163c2810ea2231c1ce82c7231a21541988bba858f48bc6ab42879ade0a041ea859f1cea20348c682c7118e0a1c6b8817f04060eac193d22f1a750b1e2f687d51ae10a1e3ea83d485030a0416383d5050e05f453942c7840631fc463837502860a14376428185021f841ea428187aa31f41408327040631ac06487d919010a064638281040631fc1ba82c718f90a061ea817d050229ca193c17f07a90b1e1458142850f231c6388223101e215c77386ec850331c44638223101e215c63e82870dd9034e63e8d8f0ea235a205cc5c50501015e3ae805701721754173834510b6200c069824980f2086a0d6cfe502de417a05cc75d0316023c0af40578eba015c0c5808f814609c202bc5b90eba062c05c818909ce1ca401289890f9e1cc430f833d011e02b43ca90b7229a184c0668f91006e4e3487a805703b645542ad8ea1086e303489f408f89ce009419e861f016206b4124808f044b121425684c6811f173c01288670e620e4c2d9814b044a010c0474225804a154c99185b302961e8c163800f006e027c23c848704490b1e13880990d260eec36b42498b9e139c4338731072616cc0a5824909b6023ca3882ad88fe129499c42718a4a16b2047c7a3011e560c5ad84d1263d023e3d18103011d09260a587a3049217ac2ba84fc84931b8c24241ad804a47da04ac09506d902e60c484e70f9e02e40678025015a187c3ca833d222d02e6058818b01720eec7f7811923164ce41008025131206b40afc32702bd06b6012833b0baa3a6474a90971eea0b1c03c85e504920f142fe92508173062c2ea82ad0c5a01e40128989067606b41388f75058e02e481194b30a310aee8ea82ba8ebb139c389c7dd0b71198e1de80910cc516be10c885f002507361c387dd00520f841da891b07be1d9438385af039a240c34d8935038a1d7413145af870e246c1ef87650fba1c4c3ee891b07be0e1c01487a30eca25bc2d787608ecb0d8498545af870e51242d784fa8ec316fc0fd821a8e270f841da882f04c60714a56921f0c4224cc055430f87ba1f5c1f087a5029a246c1ef83d90eba45cc18793ad0e250c3e12b830e8ebb097485d831c8eb70a3c8f446d7a48e0a52361d4ad1581083e361820f0dae3e6a3abcd9122ee32ca376c6ed17751d1e8ff92008d431a844be8c948e6f17cc999472784c2264c1324713875e098c3a2926285a70e9c16946c78ed61b1a382c571066a086a0efc8bd0596077c45d46fda24a1c3489346ed97461d445ac43e5876a262a04bc09703150d8e37683e48623245c188900d026a40921afc36306be29ba376c8f1008e465209ec6ed027a))))) (q (q (q (ReplayFast.packedGroup 6 0x19dc37a814d0e5e1f9c3cc81a9005a163432e806b04ca00dc0de84cf0ab1043605680ff0932124c24d86bd0d821ac408180f5029a173c4b3810d28e215543f3410d8d7a087c06a40ad81fe1b14360810301ea1c240b3817f00ae04943eb82910e12009419f8705015903fe08180f5004603fc8f0813702f60a44086806d129a55e209bc02301fe478408180f5077604dc2e58139057605e405f828107064a842ef874d0da90aee1dd801100e220a49f7875a827305f409bc02301fe00b40b84125804a0d540df857109c6167c1ea82ba81ff040c07a802301fe109c9a19339024a04dc09c81710522009419f836e82e31c241eb4139884a173c0a685a30aaa19c426d847f0c621004248852f027104de092810301ea008c9a185cf08ce118c2b985390e6220a40dd4125820603d4011842726724d0c07f84250b9e0eec0a68df30a5a228429991fd263e3fbc162847f0e6204940bf817d0fb60d0419687252396098c0f1937f2a3204dc37688c7050a208a09bd11501a23e3a092c70900ae00943d583d527fe1d4c10d40ff884a109c2e7814d0f4a06a4781878301fe14b499c8731263e0492086d3ef11da478a016c5d10da206a2011c02d020603d40b8810d0faa1cc40119414821b05c4148802d021a040c384813702fa0ca601087e6826f1e541968341096e0eec2df80110316172c0bc81e3202a4dfc12a8329026e0ce428b8331209217a483443399f0a41ac095902c8663145c24f9072865300ac89f90b722aa44d424f85e882e300b408683bb02e21f542e5817f02fa0d0419685bf002205e405881e30393072412dc79507c6181c123c28504fe2cda0e4c1ad27ae40920b8c02d021a040c07a8709029a015c01287050f560cfc8fb80ad0f4a17443eb86f703523c0c0c5815f0e664bec94f85b1222a19dc11d834d07a902b602b87ab0f2a1f9c056817b222e16fc1f1410d8dfe0f041478207067e0214a96879501de05c438280ad20ee04340df4171851e081c077810301ea0eec2e58179017e4a1c14785df01c2072439291ca81df0eec414918a805b096c08180f5048e1c240168403013e00fc23b85f50aaa015c01287ab067e1dac1ea8705000a40da016c0f50cee1c241dd832910520464089817125e603bc106802c865303d412385cf0c62134c29b85550aa6015c01287ab067e4f943b583d50e0a269a12dc10301ea091c2e78709029a038403589490aaa154c248849700ae1eac012833f0ed60f543828ecb0a42240431842478b9e0eec01b884f250e05e210fc3a728b5083e49d80d48207083c081817f0681083e0818025067d082e012833c838f18ec10d41038206071c0bf832c838f00940bac1bf065215c2081d1a7048e040c05f816f02ea071c10585df0661082e0b780bf086e0eec8fd91f510c6195c170874712ba17ec2f7865b06c20d4c3ed85df041e1da42a286ed0671071e21b825b23f6177c3714175820605d412380bf086e0eec1ec8393043e18940e3820b0d01071e123843702060e4c0e383dd0f2a02b41f1c0d11f210f7608180bf048e05d41ec84370726087c0b7862529621a021c9c0bf07250f6621b825b072747ec8fa836f92ba086a123c247086e040c170865b06de173c21580bf23f60a441a0832d0e120e4c1ebc7e70f56015a1c9c5df0ce21b8c02181bc848f0a441a0832d086e021c123436f852210dc0438103017e10bc1968341048d0cbe87981d91f1d091e398821f86de2d8a081c103086e087c0bf87dd05221f5c0428657015a1e5426384370aba10643029166843f0cb40818437043e195c21b80870682091a10fc103096e10dc1dd828f010e0cb41a084370a9201ec7c3855d0b9605f40bc8011a59a0044052410382060a4410f832d865e1a3a10fc3bb02060a447f781130232041c345821f0faa12b46658a911ab20c143ed8d5684b751947c184452259091e10e81c6843f1c240b38057004a062c1aa81bf0ae201ec194880883771c94132410382060d0419f817f0049040e1dd8fef23160d4c1b08437010e044c08c80ef020605fc10f83fd0375083e464958c838f3dd4222910a837708740218246820710dc043807b004a1c1410e8f7480ff01fc07a40e188fa083c07a402780e24fba011c037250e4bba010c7ab0e12015c1db83930b66053401286a3004251ec9918027022e028c070810316b6008c39f870706360c84a2788a682071b04a9a40e1822e003400c9323076e0e4c0a6857d092218c40bc924300da0184383876d0cce01ae23c825b01e9009e01087ab0e12015c03585830906027c3458219004d01ae2d987a300d6173c480868a80d700941c986a3264651ec3d5870900ae1f3c9a783930d460edc2d9814d0f4612bc03581790b1a1cf41f880df01460db41908257114d01ae2bd868b004f056c9de40218f561c2402b8021022e044434540218206027c1c986a30eb21b043d5870900ae1f3c0a687a300421e449df865b00d6009c03080e1248a03d42ae842302ea13f2070c10302b6160c2d9849113321412013c14d02ea06ec2c18093018a009c00983ef01c101ae3e783930d461d6408187910cb64efc04f86c10f561c2402b83b702f215f492280f50aba01ac041820e80d7196c32e808700e9008608187e90d821eac3848057076e187c012802102f215f492280f50c0a157403d806b2766) (ReplayFast.packedGroup 6 0x4d0c7b2895d0c7e10e441688ab091621944128f8b07f619fc07481a51ea908de068826d079e20ac0118af50676174c0af80250312062c1dd820727fe05848e582370e3e13ea19dc4671f0a022c2aa85d70bb612dc4148f450a2e3e4432792fb0f2e121c11d40238676008c20583ef0b690cee04383cf0046022c18985df068209a6414810484b733441428ba28047008c11ed24702bd008e0118412805b028c0c14023810e0f3c016806d00462ca40b2c08b009b0044061402d8046021c01686b10d82499c026806a805b0d0401182cb1652021c1e7832d0116096c00885c70306027c01680552a9a15cc06182690c9e1a14340402d8aa220a4849402384da0cb404380230676028c36280a111aa0f3c01681830b9601ec0b28f84805b01b401641659b620e4c1d6836f1f0e3e247c184eb2a99008e1368087079e008c845816500ab177c070402384da0cb4043834101460f3c04586c50e4a2bd43aa86810ca2193c0c18023018a01a403d8f651f0a3e347c88f4507de08f4178851700a910861dd85cb0e81104e2098bb5050a3372209c28b05122dca1e7c26d079d03be13683bb01de05e4aa085cb004a175419d812c834702ac10381a2879f0d04196812c84ef2b541428277183108260ee83cf04110ee65b5828919910c2e3ed815c85971f540a042918e861e420e8c8e10521072e0e58b6482bb0574145828517410576667828916d904ee1ec833d1eed04d63e38830826704d47a9813b208e0ee4099909c827704d47a980cd08b504d61dc909d08a6104c22c847108ca427c84d863d026a108c171813b02ba411c0da830b210e429c02f842110ea222c451842b2b5e136439a891d2149057609d845308b2119484d8471213e18f420983b9213a39c4097887510ee405c44588ad1b4a10ac85284d90c1e105421b862b0e2e428209dc13b08a611641ff848908460b8c09a8465213611c484f863d007a0ee484e82cb1c9e411c02e8e71025e113c43c9017106605740e89087038208e422e848d0942115222ec3b908a61164238909f08ca104c38b90a11c0a14ec3524423a6aa04d209dc459007a213a09ad0970772427409d9017026a411c22c845308e2427c2098465213618f42118875111610ac26c92e88847104c22984230842128424f805f1f92428c843825d2411116684c841308a60ee484e93ed2136116422e8875111610ac26c84df0c8e405a22ec41308a60ee484e8e710846411c250845ba8263f2222cd3ed213600dc325938d210d104e287841288ab23347e444538772427422983932135114e9ca806707724274328909f01ea4d6c84c445182fe031a227d0212146113624f848c88274a1c00543b98bbe0094382936d212d05a60ad81688607003420942bf86060afa1bbc377077244dc28b91468773144c1dc444582da011c082430f861e05b2221c1051b4a05b21eecf8906420f747c384f91f05110619e8f8688771a5c22a43f98b420fe2148c43b052209ec59e443b85222dc221bc4370cd510e621b866e87f710dc1fd442b886e153a210c4370841107e21b841e884710dc9264419886e130a07ac45301e9102e25a80f487df12b407a43ed897e03d21f1c45101e90f7622780f487b3116c07a43d78a9203d21e0c44501e90eb622180f48727110407a437b887603d21b7c43901e90cc622e80f48643116407a428186620c8209bc137050104368ff810c86a30edc2d7434b876e1902092c5cd069502be09280ae80ab192c02a42ab8b8e0aaa17ac35105e90d56329837a84830494120434d8c4a182219fc7d10049024e049896c84770e9c11d405580be0fb40e04045808a0154281433d889a03d2134c06904d10ce626485130a22419a198c6a920fe145c8b84325a0c2132428a911e864341f48b1851522d1053e0a785a30b1a172c90e42eb8d2a163205ac0b5117e2ae205ac0b5016e2d0203dc07b01e90b3608a92a6858b1a5c3c3873d28da120c46c42bb8022060a15cd06f228204cc7c441c98c2a0ae437e4105820a072215cc7110e2e44a210ec65f00e60baa096c21d059a3dd2082c12d02090abe6cc8f4485230a14148429d9f6e04bc7df42938d7642ca148c28904ee305a141c5870b0614c429783208503452438a910e84e70cb440a8456843f19ec36d86dc83930414487812f02663cd20d4c6e102db0c9423f80f4826f1c7409b41679efe076487141539ad2039c558413183e62ed2096c12d026a04c479b413998fa0ccc66e41378e22444a092c5a5004904368f0936b04c1040e20c80f481ff0a0c144854a817709f42b640b182a606143ee861d0162141c2dc8b19101a2394263917b0fae0962058c14d05260e141d6861d01ca00940a982070fba1d1438280b101fa254411b80bb06da067c03c829d0572167c2a140fd840e1afc0b680bd055d02ee103838512a208dc48180b3266a010445a80fd1e6902c636280ba815b0eec8ff87470cae0b846d6402da71e09ca008c709015a00442e585d107ad004608680ff09321b1408180f5077600b4058817d2af20044a3c874d02f102c608180f501fe1264086802d016202b40b840b183521cac428402d821a02b407f84990926126c36286bd0d821ac408180f5029a00b406a83a704761634266855903520eec0be95790022478c0bc80b103c61d34035872d06820cb40e4402d8bbe)) (q (ReplayFast.packedGroup 6 0x784010852b004a0014108c7ab07aa3c220f0c7130313062c0be8188835b05f40c541a18d4e42d204ac09505d505f60be8021804a05ec0f0817d044a068414d8021052a08443f380110d6a0784008809f02fa1cc434f8097250e50520d0c1e102b60894955821102f605f401185b102660ecc1148021046a06841a18237204a0ffca408097221612847f281ad250e4f5a11bc3430d8d08d60bd81e102fa0ca4114c17b02fa089495580230266139c25981a0844b028c0f0421182fa0892105c339064907860f0817d0b5907860be8524815b02b429541dfa5aa107a0e2c34f22a106f65778cb5190e328c4b58cb2834f0d0c1a082cd0026084400d8787248106964d584f101df17bc0778017240105c61e9834282cb0cc477d415f8bbe05b20aec3750e1504f6abf918d10aa0d145668337166d04ee21a91e1063104c68cb934b210a46fa07ed0511e96076482e4095812a163207dc3e307b24572077c5f10812121a074c37306e2299a062cb9317762ef459b823516e5030e0ee81f71fc502ee09d911907c63dea056c0e50c39025e27f86cf0891022e0ef8c21168501ae24f84a11ff101a638480570b6e150c05880ba80c313f4564404d81ba55c2025c3b5040e0bda022c247008a09f45e74045848e2dca011c061050a09f45e7806100f20a14025804509b209dc00383b7029a09b40be806900461f6c0268a81102a0404537835f0ea21f6c26c876b040e245479e406980c20a24142804b04ee09b4035808b012e337c2d282d7072201a204bc7db19c1022e035804b00c20a1404587db018a3332045c06b00c20a241428cdf0d9a34b425583b880d709dc022814d000e09b470d881711c6022c03588148117011403082851b0e316a035d35d11a901a617a87b880c32dcc13f8b370516012c13b814d000e09b4103817d00c20a844a2881505ae01345db8a5d02620c141224061809605f4145804509b2112c0308a5d18fa16641998d87176e1f4430b824480c305f43ea87db00c22984531861b14a101865ac87db1b0e2eea025c15f04ee001c0258547051601a2025c28505cd0116030828505ce096c13b80e9040e030c2e58061000e09b402280ad0096046c3e6404b800e09dc025817d050a12dc1eb83ef14f20e8c62a404b829a000440a404580c201e42d0827702fa030c3d580070aae012c700811b0a8a01ac05f808b08ae0d0c9a08045012e04f447881ed06b63e22025c26d000e09dc06180e90aae01841038289050a0edc08680ef01f6012c07684ab1a5903ee2ab817d040e0edc07d80fd08ae057420380a1016611da0aed4bd0cca4a14096404d876e0d5c3d3804c81fb05344dd8815034e0ad207dc207076e05341a189610712309c07e40ef850a332a074c06104fa0a145e740c380c209f414280c302821f6c5e840c380c20a140618ce0818b1b142558cc0818709dc1038007076e053413687a306161f6c16b87d107220bcc40a82a913061b2434d890b038a47fc0b791cb0556472418e406184ee001c0a6826d00c2030c0628b750f4603a410387db102a4f0c5b88b6909520ee2074c7db0281031603080c3018a1f6c5dd40c58516030c0308277029a09b40a0815d176e081c0be87a30fa20bcc52e8273048a1b341cf859d1a59030e030827704da057c29385470a86081c14582ff09cd025e20383ff2509022e2d08919232901ae08d80771c0202f405f85cf0b4215449ac82cd05c20b540de80fb290101865b98277000e0a2c030815f00d3025c273406184fe09dc003826d08260edc0a68069166e081c0be8a5f0bda01845ac40698faa2ef2030c8150712309c026c0fd11a9012e0be802394a60a2453e40078046174c0af8207000e03bc0c440078046082c9438006804701a499c8341004500ce0678031809600c428a8517200100c66e48fc0804701a40308023096e013419680308047171c011855500d24ce4495803280d30d04003404d8682001c02682cb040e09b41de92872a8101363ea81d080631e5401880cf1ff900ce19683410066001a025d003200e144c7e2403183960a14174400784da001c2e9815f040e08f40c484fb2a5a05c2003c3cf011600c40118557000e0134034806d018605bc02540698aae022c23b8407250a05f493e8069009501362ab83ff08ee01b4045804d0189001e1e780230062155c2d0808b04da050403583ff014211dc4bf816d00da247c00982ed099e001cad1814f28f24cfca36406b804600c42ab806a80970c4c0824031806208f4074832d01a200c40118f8704ee012c7c1816d12fe06941e7816502ba487cad2404b8922008c20080d100963e1c6d983cf054a022c13681a50026053c26a80dd09a63d1425b85151f222444331879a834b03447c383cf004601a403680bf1e8a03847c281830a26028c25b82cb0b8e251c30040e98062177c11e404b8142027c59482bb028100ce0118033019e4a1c0258ff480630cb40188541009601ae1e792bf04d1012e06792872672018c0b4829c8063033c011803100664a1c7fa403388d211bc23980cf250e00dc99c8ff11fe63fdc9c6804b02d218f438e86111fbe3edc0f080331d5210e2018c0d100460f3c7c392bf1e6a01ac236846128464b447c48f851eaa3e2c01881ed0452483c1f5406b81a20f3c13692bf1e6a008c7c18033046e3e24035871d0c22) (q (ReplayFast.packedGroup 6 0x134c0ba926b047a08d438180eb134901ee15f826904e601ec29c8175020a00fc077407b82fe109c231807b04b647bca40407b82fe109c2dd823d23be194411b814502ea47bc95a811f23e2007c052891f078a089c5bf8147187601ea0a2c17f02ea2482095c4d1028903463ad947f0151033613882ec804b05b401280e0806b188431186250c4e42d4899914f091627bc43687f7006a0bdc7c780d1222a3e3c0668ffb2652504c19790751bde08540f1812b206d00d63128623226618848a7848b0c4e42d401a860b1a5a1c6c386911522a60bec7c7846b277644f40bb90f285f703348658ffa85ef188c310800508e64514940864720ea04bc81b40db8906162c134813507c24a0414d893f25be028421380db00250ad62518ff2848703540a241d3a28204bc83741b387b20bcc19085151e950696139844682bb2c3456e8b2104f205720b1c273025a49f4a0984270c010526a02873c81f71e5432a87910e860c5a060c3bb040e0a3c0b186e91c022b6205ac24502f101f60d98ca502122c42014c0c7070a0ebc014828d040e390c03e87231b1901f6103828d075e01f4391896080f7040405a844b0dda3ee2017c29b078e0a62015c5f70305003e007802b029201ec01780fb018206940e982730a3a4c7a0e9c1a525ba420417b84f9025641020d2c3d922d903ee98d802f805601ec8af941720f200bc095903a805f00ac8af91fb2b3201ec07d827102d1003e015814900f60304007915f0ca20b840668ffe801f0f9c13981a503a6003c0069201005e17bc20684fd056905267858edd0c4a0bea03dc02b1f324c6c7d4402b80f63e6401583211f4100ae0158271029200ac28e82731b8e030498f402b9c5e3db421e8f2f25ba391c9a58f4d00563ec417882430946328c0988c34834b06943f842f7885e10b42f7830285eb0f5c35242f386420f647d742c3876a1c9a0d7c3430d960d02077c4cb2ad901a61c986ea80a31784356402580a200948fd405180a20f9c00084cb04e6096c034858d01de10444d5800d05850146912840d00a2103c2f781af01c10bb6139825b125d0bae11e8682816302c41758f9506de3e6a175c3c107c6455a11fccdd1a5a4b2c55841458036065c11f413584e6160ca368691026a14da05dc0bb028a54aa161c25b058601a4007888e85d334646ab8d510df62a42074c0e919550b9e69d8be91522129c6654151843605448dc42d9960a12ac58642d785ae0f8c22042d79f060f6489740579652015a108c393042100163de800485ab19d400242cd88420012165c4f700090b0e1fc8004857f1144002421d843a00120acc1590009053e0a7800485774f8400241d383a6001215ac36300090aae25880048553158400242a58a8a001214fc41700090a1e478800484ff4654002427da5ae0012139c5c7000909c62a8800484d31554002425b8b42001212cc7db000909363ea80048493172400242478fa20012122c5cb000908f63f08004846f1f7c00242358fb200120bfc17f000908ce2ee80048453176400242258b4e001210fc5a50009086e2d1800484230cf489641e1875600120ead36b23c209920e6c6510499071e00285a30c9a4c148c18700814f00142d1864d014d035e3018004811b035c15f803f011906fe9958104836f00142e385a7029613dc0d6858c8343480c132419f896e048c3ca837682bf057c00241898bbe00120c2c45f03e2075c82e418191761edc6e1405580aa00120bdc665000905d60c08004828f05d40998147104505d632c81f50655051e0eb81ef1ec5023e837832120d9015e0b688c904bd009600693d2800b0624002802507c2158c0e3821b04fa0682002c057000a023c0c24057836e06243eb8271058606240128175036e1c2402b879f02f6187429583791632051c2cf8259037e203443883a5053e067c42482010c5209c20dbc4e70966131a0d6c06d240506a6a2a811e83434aac09941958c5610520c5cb591776297c6c38ba282d7132c06a8199292213d41d3868d0a6105960d084c1097905567be83d9224105161ec833d1eae07547b340ffa59210ea075c21f127902c61ec8393067a3e4a056c1b7040501a603483d906423702034c1651b7900861ce816a800b00140d687d7035a0f840d6817b00d2141c273827b07be009438280ad04920082034c005035a05ec29580250fa608e43eb83e109ce0f7c0c58ed30329007605e93d4800b00940d6800500d2139c3f183870b56007407f9449038e0f84099401d80d200940d68705016200940d6806909ce1f8c30e801d02f600141f082f3040e0f7c07540b189ce08e413d85ff0e0610ca034c1ad02f614ac0588025255606b41f081c70266086c13e8562803b00940d6817b0a561a640e6944b028a1f741f081c7026601a4056801c828b07340d6817b0a5600143f183870b7e02ac24c88dd0352150430e80ad06f20554408880b028a086a0e6c025035a05ec2958705015a02c42738501046607341438994839b0a2428d418b8a8615bc0568079066a0084144806909cd03ae056854d051201e419a80218aca3dd2002c17d03160f840bd852b004a1874002821103c2008435282d901d61642010c02102f6040400281cd0b710786010802507aa05ec0808005039a0b642ac83df0e0a40ba0e6c4e70fa605ec0e685ff0e0640a413d85068043) (ReplayFast.packedGroup 6 0x99403181b101221c9c29d800b03da0a042cd405b875e012401e8005010e4e3404088cd08de100411e826500c60244393853b04161a92027d0dd093e438a024c087000a00ec0c484748077107401d804900b64a1c132804f0ca60ed41d44049a50e4ce40328265010e018c31082bb08e619e409a80a721761a9411a8141041500ee01d82070092188405081c52979012602d88c10cd2012202dc1970122029a024d28704c900ee01d86270092006c3268653119a099202bc1d1041500fe99e853a806b09941da826306c208348da87708033117c00c81f103ca423c1fb908c803300640c281d721f6144c87c4019a19a43142899050801b066c1a04005a7da0034047803f000a00d400c8057052a06240b683ff0802124424c81970486536c32d865f0852096415e805b0ece0d041a183b5035e02340b895190716405413540578312023c01f8005006a00340b6840109321ccc0cb940300ad023e0068019006a001401f808f0536029413491e10edd02960068005003200d401f808f02da124420084db0536056410d80a5043a478432f9403118a488401589010c6202640c140a58536011412f408f88ca11a401b830e807f4fb4002801903f5001601a8019001a10c4328846308ce001402986230c4219e415d848302ea05fc1ef83e1014a06b40a38bf9007e043c1448c7d066a04b2029c21b00a5001600684630ca200d400c821b000a014e00d91830d6219f2002c46708c610c431186210cf2001415d857300a60a6c0a3808f28f2025eabc815b02c205c2047c4670c46188433c800508c60aec2b9805308620a6c0a38483084e023c1a08013024a248c3f2815b01e60402047c03f013e050414d814705de060c08d834080a7120c21891e100e64d0c2b48053007e050414d810e80a7004c0928923054e1f940ad80af020100d600c800d0436028404d8053011e194423386b9057615cc8c1858b0b12006c33c82d5006a47840399343280650a409282c70fc900d62338573057610c404d80a1012e109c009803501770f7c1f08146806b188c00282d50cf216242c5809b01421f940928341028e3d74118829910f60ef415180db08ae19e401a80d30e1a09ba04bc623000a19e4233843101461a24a3c809707be04ba04bc2d50fca025c0c1402f85320ef4017408fa7da057c029c09b0142003410d83f508c21004231849100564784029805b8302016c1d081d91d0d014e1fa8019001a118c10d80a10136118420084910056478450083ff00a610a411480ee80a70fd400c800d08c6086c050809b08c21004248802b23c20af4051801300a615ec122814f03ce4aec067405384360034050809b07ea11842008463092200ac8f1863723ca004c00c849923c20acc15e8a010d4a0ffc2c681fb01ba036406f808f06861c5c306821500320034244838905be1d9c3d585e3116222ac21b402b84e61bcc21383a711a50066006821b000603f420188c90922026c00c8273084e234a00cc0fd1192089c00680bb00321ab416484030802014c0018155001e4dac0c880a30055064611e894d031f08d438141558136028c214932706ba0f44015c02b068103f600680bb01fa10a40c490bf02d903f600680bb03120ab2024c21b009102ee10d865108c6189c00d80498cfe460a00cc70f031200340b6805308023bcc4ae400f803623040d8400d8312003c006808702d9003e32886810c4e003498a843123ea062405d400da636012400795a907ea47d415e938f00e2003400c934b04e60f6c90b8729053618c4016400f809256a4007401583c21f92007d26703120fd48fa80012a360c841ec8fab02aa0fd41f9800f0d0e47d4a8d83d906423dac3228f5b0c3228041398191002a14b498f4015aa360c8407e827307b23d6c0c78f6b05e64b1c17884e1002a26ba0c8c2730a5e4c7a024c3f523ea1dbc8fa83f512ba0124291895f0c66062413f819102ab465c84281b30d49033e067825e81eb03d40aa41919ed203d48904177832212e20b4c3a7080200020acc1592b1204cc0f781f11ef905660ac8f55026607e4857415982b23e240f68f7482b307ac6a641458a52048a058c477016104be0b48104823f25143f2410f85de06d41e640f586420cc47bd40ef84360e9c8f1801b00321204aac40cda23a144c832408faa3603f428a8faf220a076486b408387e2054203dc0c91b25019e11e8259049a28246ab8d5919960e7c0338a910a3e2e7419b8ee70b7a137442b8d45055234ea034cccb073e147c5048023173a55542de885705523512033c2591aae08f46658375049a35640be8b0d0372328c0a5839f171a30d40338d3b02b231ac0c48229021e2e740228ee7027a2154a7284b680cf08f4665824d1ab205f458682591aae2e3461a83750372328c2e2814b073e28243848597069231ac0878b9d17d2011419b8d630c7219849cd874f0e961a740ff405da0da450489b914300ba1c44226404780ce011c08282d700d20f641ee86512631011e033810505ae0f6419080472a9a3e22033c06707ea0bd401e80cd07ae01ec041808f025e05a481683ad206101ee1a680cd0d49019e03d80f506f6019c09781d3086241aa033c07b01ea08440339347086240c203dd069025e40ac9a3806704210136139826900f611ac29a853b02fe013203dc26904e601ec23b829f0a6a)))) (q (q (ReplayFast.packedGroup 6 0x31340768c3880bb0fbc033405b8032093412c817d14fe29b45598ab500b30c9c033405781ce16640ab8975101900e612d84cb0071011e0438341065a0ae402383311f0d01561228151045900a6392931b0051006611e8259049a019c00c805519c6019c11e824d04b2006402a80570b86063429e88b91699015e12c824d02ba2c8a00cc0190d5e09dc5dd8b49052e2b1202ac8ff047a09641268067063e17044ad805500ae0d1c02c86e704f20b9202ccb4b15be0a146bc405791360f243738855049e2b7a02ac95b06ea226c1e48855049e1fb2028c341065a048c03c82ae809f010c39c404d876a478c8f2810d06c21dc201fd573294a098a01acfb3119202c2018d1e1043a14e2016c4570053019c03582b522750056ae08cb2801f18ac122814d0b1a123c369400d8ca60e9c1da826728fe380420d836109a21e1c18d88d904ce0d9c1a98361047a08cc04a809f0305002e002800d03120384a44800a801b097c0c180a30089002e10d821d23c24d0c6e282c4800b001400581890052003c026817b016203843128403001a24fc33e94ad002a00c4488803f01160d04027802d119204cc0b38051006a03aa028c341048a0edc0d782190222046c041402d8682086c01683b70bee22640d7404f83a24e840a0400d80160624002804d01c202c4312800f0052092449f867d002a17e4006404d8016062400280e1001e1a0a01fc3431cb2051a007c0050312002c05880e1001e00cc327803f00930a7cab2403f8312003c002800b00ce1a94081803f07ae3e6a01fc00f00fd00ce07093190161003e0058189000a038433b80b10c4a1244121840302f600a412c87250e622b2400780330686115c0a38fcb025900ee1968341033d00ce00d80d504361c9411484d7001e2344a8c815b2ad900a60bf823d005200ec0058189000a02c420180330162189499e94ad007e0f7c1f086a504160ddc0fa8208807f02c431294ad02460be423d80ba805300ec0058189000a02c420180330c4a00fc0bf83df07c24cf449f94ad028e232401487f3023a013201dc2eb0067002c0028054806300541a0834329820a6414d8207076a0a840c3811e802b01e4005800500620054019803b03e6115c02482990536013ca608814809f36ec24f8dca8093012424f87151ef101267bf81e903ee07747af8fab06aa3dba019c3371995005601882e3001600147c280331f1a005424f8f750e2a0a1466440339f0a00cc0249057025901264ae9431028d00ce14c825504a608e40198f291eca128432581df038100c60058005006200ee0c4893e80630cb40058005006201e47c2403180620cb40058079002b0a6c14c84891f1a127c3218033083e21cc43e84190e221c347c48f8b0c421b3499e80148067017c02c8f6504a23ca2018c32d000e55f4005c1890066002c9768245250205e41db9277069e0d640bf84f3010e05f4002803100ce0964017832d068211d41ff926b28761ab444194cf0e52128c149403180160914043803325da4a040bc83b7069e1254279817f02fa001414c81d1006211d41ff926b06820c42018c0310c46188449987e4806300fc99e805680330cdc18f400b831200ec00c803109e60e3c01992ed049a001400591cf009100c616784b6801700ec0438005003200bc47c938d08ea13cc1c7803325da019c11e84b70306028c46482951652002c10980cd03b6013a017c41d00a5006601d808700660014017818908ea23e41ff801909e64e341c783f10062060c0c782290d4a0f841ef81c902ee0ac424740318436052c3f4817505320744105803124ca3a22018c1c904521c642474019807613cc1c78033045600bc0438005031223e49c692ed08ea0ec402d829907b608dc04280310032014413e405b9fd23ef47f387af00fa144c35685e1096d00be017808680af0a6402b86a4805f00cc01d802f08e60efc99e800525da0124352402f88e600cc20e81c7007617bc31186210c4e073c82692872672018c32386a500b61e4411a802f030607440b081710621016e9438033000a012647f80308077001401d841d0092021c029805b0c4215cc94082ca80b74a0401f40538cee19e40294049a55e00ee01d8269010d00ee01980050912021c23a88f900760ffc1ef823d046a05d41f087030f8a4bb49c6884f009204dc02e822b05390126024822b01860c42024c289062100ee002847511f200cc9438183271a028c4648295165223fc3d74033800a00cc043803b00b609cc13483e10092060c0a58807006e4e34040884f12560b2c2c18585011a11d420095a92656028c14d806704b2090c030893502ca0b741fe8203016e533a02dc049031200cc02d8065011b1cc4016829a80cb0f84019405b806613cc1c7803b010e001423a88f9271a016c14688c900321a9202dc005006600ec279838f010e11d447c938d080212dc7798018807700cc2798087000a06241ed803b05361cc412c872908ea23e41a0834307fe1004464938d119a0ed43b3826b2a3238fc0be932a807700ec024d287059900ee01983db005900ce01d8049007a0014043938d01022334237840104ca018c0cb809100ca12dc019805b0415019613284010122065c002853b0e4e0ed48e1403384ca12dc019805b8586544a01dc049007a001401d83af00b6021c9c68081119a11bc200823d129a) (q (ReplayFast.packedGroup 6 0x400680b10c4a4c642fd86530e6204fc00c81890002000c0c183bb001a021c058816f017e004c25b864f0ca6015c355832d06ed004e312872b034a14ec3278058801b505c8fd806d016900060c48003030600641dd808701c247d400082e102de196c35580468003000c0c180190776021c0c480e1001a009400091f502da096405a8e01022604642978055068249ac90085232a1e0b740ce818a801b421421e80b48017060c001c06700060fba003c7310375000e005817d00320034001828f000e0d041a182a1002e004c134801e802f00340038343071600641a083b502960a8464b800b049a005a009c00706820d0c150801900060a3c006800b02fa004c00fd1e323ca1dc4a2a89a880270034003834307164fb400c8003051e002c0be84250e621cbc394816d11924cac26d81712b0618bc0d34007801a05f40038013084e4ce40be800d000e004c13481bf02fa0034003801304d2000c398816d0e521094213825904e600641da8225029614bc299824b003e0c340b0836d0e0e0b4c3178405042e115c0568eca803f0ed418c826b06ca480c2c6401380320ed48f080130252009c1cb813a8027478400c83b5049a1aac94d865b0521001e006800b02fa019c126832d000e4e4413488a1028a12dc02881cb20ee12ac3504007801a4fb40be8007024606fa003c00d0032000c147800b02fa109c0d481be8007000c003800d084a09a4196801f002605f4126933902c5000e0b0802d005e0c3400c800d0026007c01581150a5e0894212826904e60ed412c800b0296093499c80950f4e0da400183a70cf205b40ac84051592085c04e8457018900be00c800d0026007c015826902fa4ce40df402d80320034009801f005609a41da817d005a10d4296929b06c20d940db8260805b00640068013003e00ac13983b5001608940a583190d560bf41b2852f06fe09d2015d1e123ca4fbc17e401f8026003400c824d00e210a4039842703aa001c1da80fb0d55004e006800b02960064126834106860ed41c582a1192e004c00bc01700e210a421380f9090e00aa009c01902fa002c006834106860e2c0098269076a49f400f820d01ee09842c28307061200c200fc17d24fa003400c800b06820d0c1c58013084a08941da814b0542325c1178487031208a449280a90082136c00f817080270ed4009804c803f19e439e841a802704a45a98121060e098400f82070151001e25b817d06820cb409180071b32417a006c00d001605f400c8013031200b405880e1076a1cc4392802f008600cc0e180752742519a019c01902fa002c0068189005a0ed400980e10e621c9405880d1243a013a017c12916a60342009c1890032004c39887250f924ce2009c17d001a00b4279838f100e002c00c824d11f24e34040801700261bc437a8729090e0f94015c229005500b6126803a805708940a587370475004e00580190f920a3c093400d84d2004c070800d08e9004e134827302fa08940a580190e6219dc33c872b0e4a0e9c02c858d0a6e035c0d58315034100360be826904b209cc0058067003209344038e37007200f420a9423032a4e34040884f0bde14ec3008773076a003439983970eb609ac136802b0402004c0c68b05163e239c567401382e602dc73c8cc319ca239c5e9400d80320ed40be88070016019c1268729009609841b0802b008a016c062400b82fa0064009800b001a021c403802d04d200bc9f6803708ea4e342008800801b00640058273029600cc134800d0de605b4024c1690802083c02c931e801b002c0be803304d209cc00c8013044a052c33b86790e561c941d380590b1a003402480b080b3160c0954049801609cc0a5931e8067062400c80a30026002c02c8725039a00cc058864f0091016602280f4801b09a41398019035a09949a18569001900b600584f30f6a021c13487a704e613440a8817d0a6e00dc46c952e80170064051801302fa12dc01680050bf6002c39281d500b213cc3e4868a80b300b4033804500f20162005c019014605f400984b7005a00142f9805f00ba002c0c4865701c1017e04f81b0805b0114562802d16e5017625b80a3002605f42798807071e01740228067158a02dc1ca405d8146004c00285f30bf63c6c022817d100e021c0338189250650bc232938d00b704cc3d784a121ba076c88e402d873a04f2015c01906464a6c1964013845206240be87290e62089402d82590146052c04f932b061e232424880130056038404383ff0ad6025c16e802c8057004c398809f061e124400c872900b608940a5807100e60e5c01583e90002011c1da8283026100ae009807302fa1cc404f830f07ea124400c80a311920894995826d04b2052c1ff84010852090c39e809705ba0af43368bcb02862b12009c17d0e62027c187849101462324112816126560264136825900ce004c99c80e100ba0ffc200802b23c2478c2fd950f000a0adc0b884570cda0634562405d844a052c1f484d3085d016e0be880703121cc4070806d24f901667bc849f1efd015e1a083b7035d006600c817f00ae093412c8bbd16922dcc02c8bba80af016c126818904b209dc02e805f00ae32fc255806680af016c0c4825904ee093402e805f19c20e04076805719a1017e773833710aa215c35b88e5101e53fc02f806722f6539c6c9405f9856) (ReplayFast.packedGroup 5 0x6e773800a8033000400c8025163a007c5588007004e364400d82371b1d009e11a80258306007e000801902ea337200cc01902ea12cc665401983060064527801f159e3b4c11b8b1e803f08dc11a800100322c3459086d9004a031c47f801f15b9009600c8b21163e0b645868a4f29ce23a437c87bf15de1dcc4b28ae31b0e03945878f090e92402c0028088803312cc00c401f8e0609ec5754019803e08d45488d592a9230d411b8cc70031007e00f82370039007e11a80c9156a30147698237003100766ab8a911da62fa200dc0010bce2d4440d8c4b101e331c76d8c008033355c03d8b1e802f00046b4815315623374a6c8c4a8027545cabf401180022382006c38d05421e8c03b8815192e0034120400f8f461de2006c25901fd002e0008bb4800f019c6a84003843e1e8c265800f050d000611e8003030609140a68007000200640c4800b051e003484586c501421bd446a801101360c3c10c8401263e0164009400d8032002c103828f046606241dd8259000e0004001801701c204348ff8427003603041a18579001a068a00dc019040e0a3c1dd8245029a1c840cc86b304ce509c0a48696802f000c059400b8006002c055401380320eec00d400b8016062400c83bb0026005c00dc0b5017e006c8f091e50d55005e0c480070002006408b801b23c2005a00dc00700024c840704017822e0eec21a93ef23c6007426d82c08027004400c400b800616fc001800b0155003670080bd023605b4070814d0886111434b834b06a2094412e873302d64fd2005c007031205b400086f3048a05340248018800f000400c86770cf20e9c006800700da032c8e882730e621c94395805900160eec009942706c20d4c11980110129004e00c83b5001a001c06580010cf219dc39580590e6209cc03691d108c6119c1d3811b046614e42c6878700a6024c2b48016800f0004006846b08ce006400583bb016a1a247009343000d00360018183000219e433b83a7000600640a6800d00260d041a1881503124a1c80a80b08027062400c800d017e000c0099287266a013c0584017a50e4afc082401380320034009825715ea1cac39283bb048a053400086790cee086ca04816f00361c1c1b5823b250e124405840138e4a1cc400680190776091400086790cee09341c18263006a0b44009816f0eca18043ca8377096d004e00c8457065a1cec01f400d831200641dd80b5250200641dd80b5029a000433c80b1001a01bc97a88fb062a4be400c83bb016a000433c86770836004c92084570051004e00c800313421c94014826716fe115a006c7250fea0062000c0030032021c0c481830776))) (q (ReplayFast.packedGroup 4 0xb200bc7a3000605f40bf814d09d200c400b84dd102a0052005c5c1073e00cc001817d02fe05342cf85ed040a0c9c31a802d007200dc0158389076e081c61380230016001402440138966004c42b801a802712cc006824729ce00d2006c00302fa12cc014400380320f0c0c1804b003e0064009800d161a000c33980a3159d003600982470096003401280a300410096012801e801b007c006802589663562006c1070312004c0a5804b0032007c14583c32a92032461a80a30172042c5f48ca3096e256407883b510aa00f4265800d0685008600f80190b8a03240108be8802700641e18025003e013400c83c3002612dc00f839d009e355c0288be905b6064c08381091a76010c3c682a480a3028c025404f8966007a009c04f00320e7400f828b2afe004c8c6833710aa0f2c1ba8bba809f007c026c4b31619012e16c804b0032007c0268d3312d63462026c01f048e25c469a404b8976007a001c247164100060008002802b000400a4049800208fa023c00105d1010e00081bc808300043ab403f800204e201ec2291c5500ee0008d908073000465940378002312a01ac0011b1d00ce0008a38806300046b4402f80023372016c00118f900ae0008c00805300045584027800234b2012c0010fc9007e0008019163a001ca7d918d10aa) (q (ReplayFast.packedGroup 3 0x2e72006c001001a3564001817d1522001c145837300160f2c42b880f044634ec0bf8068801b0004001817d1522001c145837300160f2c42b824729ce355a005c001000e0a2c001817d152205341cf839b0732356461a8ca30f4a091c40a8d57296e31aa004c003000205f454880071a32011c004839f048e3562000c00302fa05fc00684b3002600ec1cf800b006a1e8c0008017004e01242ce826d00220c8c00a8301007d000601d800b006a0e7c001837302fa05fc022802b01d218d442a8857087e16644728839005a00c4a8a8c850ec61a64000822100820804007401789660034009803b001600d41cf801703fa) (ReplayFast.packedGroup 2 0x3000205fc66584b3005d0006001817d02fe00040038a9105160dcc0048005003a2fa421f8c6b067e35641cf8cab05ce215c3b1880f06fa0fb407183ff05550016004800302fa00045488373000e0a2c00583cb10ae203c1118d3b001a355c8db8759000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35066 : (runProg 6 (evenMask 217) (s35066,get4 s35066 0) p35066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h40 h60 h64 h70 h72 h76 h80 h84 h103 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35066 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3393,Z7138,(R u1 Z3 1)⟩,⟨Z1042,(R Z4628 u103 103),Z1042,Z1042⟩,⟨Z1750,(R (R Z5503 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u113 Z2515 113),Z6162,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3710,Z7383,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1216,Z5146,Z1216,Z1216⟩,⟨(R u109 Z1905 109),(R (R Z5651 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6422,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z508 u76 76),Z4147,Z7618,(R Z508 u76 76)⟩,⟨Z1390,Z5279,Z1390,Z1390⟩,⟨Z2182,Z5774,Z2182,Z2182⟩,⟨(R Z2836 u103 103),Z6636,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 Z819 80),Z4362,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1510 29),(R Z5377 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2321 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3023 u60 60),Z6826,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,Z7209,(R u65 Z29 65)⟩,⟨(R Z1119 u6 6),Z4671,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1789,Z5545,Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z6220,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u70 Z292 70),Z3767,Z7507,(R u70 Z292 70)⟩,⟨(R u93 Z1281 93),Z5178,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 Z1984 40),(R Z5683 u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2749,Z6458,Z2749,Z2749⟩⟩,⟨⟨(R Z560 u76 76),Z4210,Z7667,(R Z560 u76 76)⟩,⟨Z1412,(R (R Z5311 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2219,(R (R Z5804 u60 60) u124 124),Z2219,Z2219⟩,⟨(R u128 Z2868 128),Z6704,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z894,Z4442,Z894,Z894⟩,⟨(R u29 Z1564 29),(R Z5399 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z5966,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6864,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3542,Z7278,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1161,Z4718,Z1161,Z1161⟩,⟨(R u40 Z1823 40),Z5576,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2586 49),Z6276,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3842,Z7527,(R Z347 u72 72)⟩,⟨Z1337,(R Z5203 u84 84),Z1337,Z1337⟩,⟨(R u40 (R u8 Z2050 8) 40),Z5723,(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨Z2774,Z6508,Z2774,Z2774⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4250,Z7712,(R (R u12 Z588 12) u16 16)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5332 u84 84) u103 103),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2242,(R Z5823 u103 103),Z2242,Z2242⟩,⟨(R u113 Z2933 113),Z6766,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z962,Z4519,Z962,Z962⟩,⟨Z1604,Z5420,Z1604,Z1604⟩,⟨(R u45 Z2396 45),Z6006,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3234 u64 64),Z7059,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,Z7334,(R u65 Z115 65)⟩,⟨Z1195,(R Z5086 u84 84),Z1195,Z1195⟩,⟨Z1846,(R (R Z5614 u60 60) u124 124),Z1846,Z1846⟩,⟨Z2626,Z6378,Z2626,Z2626⟩⟩,⟨⟨Z455,Z3878,Z7572,Z455⟩,⟨Z1359,Z5234,Z1359,Z1359⟩,⟨Z2152,(R (R Z5750 u60 60) u124 124),Z2152,Z2152⟩,⟨Z2802,Z6556,Z2802,Z2802⟩⟩,⟨⟨(R u80 (R u70 Z711 70) 80),(R (R (R Z4302 u60 60) u84 84) u124 124),Z7761,(R u80 (R u70 Z711 70) 80)⟩,⟨(R u93 Z1493 93),(R Z5358 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z5842,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,Z6803,Z2990,Z2990⟩⟩,⟨⟨Z996,(R (R Z4579 u60 60) u124 124),Z996,Z996⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5477,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2490 49),Z6122,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3310 128),Z7100,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3433,Z7165,(R u1 Z16 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z4637 u60 60) u103 103) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1755,Z5516,Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z6182,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3722,Z7490,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u8 Z1220 8),Z5160,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1924,(R Z5664 u103 103),Z1924,Z1924⟩,⟨(R u49 Z2694 49),Z6430,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u12 Z518 12),Z4167,Z7633,(R u12 Z518 12)⟩,⟨Z1395,(R Z5287 u103 103),Z1395,Z1395⟩,⟨Z2186,Z5782,Z2186,Z2186⟩,⟨Z2840,Z6654,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4386,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1531 93),(R Z5381 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),(R (R Z5866 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3042,Z6833,Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7234,Z35⟩,⟨Z1128,(R (R Z4683 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1801,Z5555,Z1801,Z1801⟩,⟨(R u113 Z2553 113),Z6242,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3793,Z7512,(R (R u70 Z296 70) u72 72)⟩,⟨(R u93 Z1293 93),Z5183,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 Z2033 40),Z5697,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2755,Z6470,Z2755,Z2755⟩⟩,⟨⟨Z564,(R Z4223 u103 103),Z7678,Z564⟩,⟨(R u12 Z1416 12),(R Z5316 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2224,Z5809,Z2224,Z2224⟩,⟨(R u128 Z2875 128),Z6737,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z927,(R (R Z4458 u60 60) u124 124),Z927,Z927⟩,⟨(R u29 Z1568 29),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2360 109),Z5978,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6869,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,Z7309,(R u65 Z71 65)⟩,⟨Z1173,(R (R Z4727 u60 60) u124 124),Z1173,Z1173⟩,⟨Z1827,Z5580,Z1827,Z1827⟩,⟨(R u49 Z2590 49),Z6288,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3848,Z7535,(R (R Z351 u72 72) u103 103)⟩,⟨Z1344,Z5211,Z1344,Z1344⟩,⟨(R u45 Z2095 45),(R Z5728 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2778,Z6520,Z2778,Z2778⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4275 u84 84),Z7719,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1473 29),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2251 12),(R Z5828 u103 103),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2946,Z6772,Z2946,Z2946⟩⟩,⟨⟨Z982,Z4531,Z982,Z982⟩,⟨(R (R Z1629 u16 16) u64 64),Z5438,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2411 109),Z6014,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 Z3243 128),Z7083,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,Z7343,(R u65 Z125 65)⟩,⟨Z1199,Z5109,Z1199,Z1199⟩,⟨Z1853,(R Z5627 u103 103),Z1853,Z1853⟩,⟨Z2647,Z6386,Z2647,Z2647⟩⟩,⟨⟨(R u12 Z475 12),Z3882,Z7579,(R u12 Z475 12)⟩,⟨Z1370,Z5252,Z1370,Z1370⟩,⟨Z2161,Z5754,Z2161,Z2161⟩,⟨Z2808,Z6576,Z2808,Z2808⟩⟩,⟨⟨(R Z745 u16 16),Z4314,Z7785,(R Z745 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5364 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2302 45),(R (R Z5847 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2994 u124 124),Z6811,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z1000,(R Z4592 u103 103),Z1000,Z1000⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2500 49),Z6132,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u128 Z3314 128),Z7111,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,Z7181,(R u65 Z21 65)⟩,⟨(R u93 Z1088 93),(R Z4642 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1761,Z5527,Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z6190,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,Z7495,(R u65 Z232 65)⟩,⟨Z1236,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1236,Z1236⟩,⟨(R u70 Z1957 70),Z5671,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u113 Z2719 113),Z6440,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z550,(R (R Z4179 u60 60) u124 124),Z7638,Z550⟩,⟨Z1402,Z5299,Z1402,Z1402⟩,⟨Z2197,Z5788,Z2197,Z2197⟩,⟨(R u40 Z2846 40),Z6668,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4406,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),(R Z5386 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2330 45),(R (R Z5870 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3046 u124 124),Z6837,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,Z7242,(R u1 Z43 1)⟩,⟨(R u70 Z1135 70),(R (R Z4700 u60 60) u124 124),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R Z1814 u103 103),(R Z5561 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2557 113),Z6252,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3811,Z7517,Z300⟩,⟨Z1321,(R (R Z5187 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u40 (R u8 Z2039 8) 40),Z5701,(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,⟨Z2763,Z6478,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z573 12),Z4236,Z7691,(R u12 Z573 12)⟩,⟨Z1424,(R Z5321 u84 84),Z1424,Z1424⟩,⟨Z2232,Z5813,Z2232,Z2232⟩,⟨(R u128 Z2884 128),Z6748,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4482 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1582 93),(R Z5410 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2364 109),Z5986,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3181 u64 64),Z6874,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,Z7314,(R u1 Z91 1)⟩,⟨Z1180,(R Z5075 u84 84),Z1180,Z1180⟩,⟨(R u40 Z1831 40),Z5592,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2604 113),Z6356,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z3861,Z7550,(R u40 (R u8 Z372 8) 40)⟩,⟨Z1348,Z5224,Z1348,Z1348⟩,⟨(R u109 Z2121 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2782,Z6536,Z2782,Z2782⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4280 u84 84),Z7725,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5344 u84 84) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2269,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2269,Z2269⟩,⟨Z2965,Z6793,Z2965,Z2965⟩⟩,⟨⟨(R Z986 u84 84),Z4539,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u80 Z1638 80),Z5462,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2424 109),Z6022,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3293 128),Z7088,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,Z7348,(R u65 Z129 65)⟩,⟨Z1203,Z5122,Z1203,Z1203⟩,⟨Z1860,(R (R Z5635 u60 60) u124 124),Z1860,Z1860⟩,⟨(R Z2652 u60 60),Z6402,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z492,Z3886,Z7584,Z492⟩,⟨Z1380,Z5259,Z1380,Z1380⟩,⟨Z2171,(R Z5762 u103 103),Z2171,Z2171⟩,⟨Z2817,Z6584,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z756 80),Z4334,Z7821,(R u80 Z756 80)⟩,⟨(R u29 Z1502 29),(R Z5369 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),(R (R Z5851 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2998 u124 124),Z6815,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z1004,Z4607,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5492,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6144,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,Z7118,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,Z7204,(R u65 Z25 65)⟩,⟨Z1108,Z4652,Z1108,Z1108⟩,⟨Z1770,(R (R Z5539 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u49 Z2529 49),Z6200,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u70 Z282 70),Z3762,Z7502,(R u70 Z282 70)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5174,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u70 Z1969 70),Z5676,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2734,Z6451,Z2734,Z2734⟩⟩,⟨⟨Z556,(R Z4190 u84 84),Z7645,Z556⟩,⟨Z1408,Z5305,Z1408,Z1408⟩,⟨Z2211,(R (R (R Z5793 u60 60) u103 103) u124 124),Z2211,Z2211⟩,⟨Z2853,Z6682,Z2853,Z2853⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4418,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z5392 u84 84) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),Z5958,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3050 u124 124),Z6843,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,Z7250,(R u65 Z63 65)⟩,⟨Z1148,(R (R Z4709 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u40 Z1819 40),(R (R Z5569 u60 60) u124 124),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2576 49),Z6260,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3821,Z7522,(R u8 Z310 8)⟩,⟨Z1328,(R Z5194 u84 84),Z1328,Z1328⟩,⟨(R u40 (R u8 Z2045 8) 40),Z5712,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨Z2770,Z6488,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4242 u60 60) u124 124),Z7699,(R u12 Z580 12)⟩,⟨Z1440,(R Z5327 u84 84),Z1440,Z1440⟩,⟨Z2238,(R Z5819 u103 103),Z2238,Z2238⟩,⟨(R u49 Z2908 49),Z6759,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z953,(R (R Z4503 u60 60) u124 124),Z953,Z953⟩,⟨(R u93 Z1592 93),(R Z5414 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2385 45),Z5994,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3209,Z7050,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,Z7320,(R u1 Z101 1)⟩,⟨Z1187,(R Z5082 u84 84),Z1187,Z1187⟩,⟨(R u40 Z1835 40),Z5603,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2614 113),Z6366,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3874,Z7559,(R u65 Z441 65)⟩,⟨Z1355,Z5230,Z1355,Z1355⟩,⟨Z2136,Z5745,Z2136,Z2136⟩,⟨Z2795,Z6548,Z2795,Z2795⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),(R Z4288 u84 84),Z7735,(R (R Z695 u6 6) u16 16)⟩,⟨(R u93 Z1489 93),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R (R Z5836 u60 60) u103 103) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2978,Z6799,Z2978,Z2978⟩⟩,⟨⟨Z992,Z4547,Z992,Z992⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5466,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6114,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3300 128),Z7092,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3651,Z7357,(R u12 (R u8 Z158 8) 12)⟩,⟨(R u8 Z1209 8),(R Z5140 u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1867 u104 104),(R (R Z5644 u60 60) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2666,Z6410,Z2666,Z2666⟩⟩,⟨⟨Z504,(R Z4126 u84 84),Z7599,Z504⟩,⟨Z1384,(R Z5269 u103 103),Z1384,Z1384⟩,⟨Z2177,(R Z5766 u103 103),Z2177,Z2177⟩,⟨Z2828,Z6596,Z2828,Z2828⟩⟩,⟨⟨Z776,Z4350,Z7844,Z776⟩,⟨(R u29 Z1506 29),(R Z5373 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),Z5855,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3015,Z6820,Z3015,Z3015⟩⟩,⟨⟨Z1008,Z4618,Z1008,Z1008⟩,⟨Z1735,Z5499,Z1735,Z1735⟩,⟨(R u113 Z2511 113),Z6152,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3331,Z7124,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3395,Z7143,(R u1 Z6 1)⟩,⟨(R u29 Z1044 29),(R Z4630 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1751,(R (R Z5506 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u113 Z2516 113),Z6164,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3715,Z7386,(R (R Z189 u72 72) u76 76)⟩,⟨(R u8 Z1217 8),(R Z5149 u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 Z1906 109),Z5653,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6424,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4159 u103 103),Z7620,(R Z509 u76 76)⟩,⟨Z1392,Z5281,Z1392,Z1392⟩,⟨Z2183,(R (R Z5776 u60 60) u124 124),Z2183,Z2183⟩,⟨(R Z2837 u103 103),Z6638,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4366,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1527 93),(R Z5378 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),(R (R Z5863 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3037,Z6829,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,Z7210,(R u65 Z31 65)⟩,⟨Z1122,Z4678,Z1122,Z1122⟩,⟨Z1791,(R (R Z5548 u60 60) u124 124),Z1791,Z1791⟩,⟨(R u113 Z2550 113),Z6224,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u70 Z293 70),Z3769,Z7508,(R u70 Z293 70)⟩,⟨(R u93 Z1286 93),Z5179,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z1987 40),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2750,Z6460,Z2750,Z2750⟩⟩,⟨⟨(R Z561 u76 76),Z4211,Z7671,(R Z561 u76 76)⟩,⟨Z1413,Z5312,Z1413,Z1413⟩,⟨Z2220,Z5806,Z2220,Z2220⟩,⟨Z2870,Z6734,Z2870,Z2870⟩⟩,⟨⟨Z906,Z4444,Z906,Z906⟩,⟨(R u29 Z1565 29),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),Z5968,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6865,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3566,Z7285,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1167,(R (R Z4722 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u40 Z1824 40),Z5577,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2587 49),Z6278,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3843,Z7532,(R (R Z348 u72 72) u103 103)⟩,⟨Z1341,(R Z5204 u84 84),Z1341,Z1341⟩,⟨(R u40 Z2051 40),Z5724,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2775,Z6510,Z2775,Z2775⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4253 u84 84),Z7714,(R (R u12 Z590 12) u16 16)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5334 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2243,(R Z5824 u103 103),Z2243,Z2243⟩,⟨(R u113 Z2934 113),Z6767,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z979,(R Z4522 u103 103),Z979,Z979⟩,⟨Z1606,Z5425,Z1606,Z1606⟩,⟨(R u45 Z2397 45),Z6008,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3235 u64 64),Z7061,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,Z7336,(R u65 Z116 65)⟩,⟨Z1196,(R Z5087 u84 84),Z1196,Z1196⟩,⟨Z1847,Z5619,Z1847,Z1847⟩,⟨Z2628,Z6380,Z2628,Z2628⟩⟩,⟨⟨Z459,Z3879,Z7574,Z459⟩,⟨Z1360,(R (R Z5244 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2156,(R (R Z5751 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2804,Z6560,Z2804,Z2804⟩⟩,⟨⟨(R u80 (R u70 Z712 70) 80),(R (R (R Z4303 u60 60) u84 84) u124 124),Z7776,(R u80 (R u70 Z712 70) 80)⟩,⟨(R u93 Z1494 93),(R Z5359 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2298 45),Z5843,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2991,Z6806,Z2991,Z2991⟩⟩,⟨⟨Z997,(R (R Z4580 u60 60) u124 124),Z997,Z997⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5481 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2491 49),Z6124,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7101,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,Z7174,(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1756,(R (R Z5518 u60 60) u124 124),Z1756,Z1756⟩,⟨Z2522,Z6184,Z2522,Z2522⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3729,Z7491,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u8 Z1221 8),(R Z5166 u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u40 Z1936 40),Z5666,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2708 113),Z6432,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z519 12),Z4174,Z7634,(R u12 Z519 12)⟩,⟨Z1396,(R Z5288 u103 103),Z1396,Z1396⟩,⟨Z2187,(R (R Z5783 u60 60) u124 124),Z2187,Z2187⟩,⟨Z2841,Z6656,Z2841,Z2841⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4390 u103 103),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1532 93),(R (R Z5382 u84 84) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2326 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3043,Z6834,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,Z7238,(R u1 Z37 1)⟩,⟨(R u70 Z1131 70),(R (R Z4697 u60 60) u124 124),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1811,(R (R Z5556 u60 60) u124 124),Z1811,Z1811⟩,⟨(R u113 Z2554 113),Z6246,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u72 72),Z3794,Z7513,(R (R u70 Z297 70) u72 72)⟩,⟨Z1304,(R (R Z5184 u60 60) u124 124),Z1304,Z1304⟩,⟨(R u40 (R u8 Z2034 8) 40),Z5698,(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,⟨Z2757,Z6472,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z567 12),Z4227,Z7680,(R u12 Z567 12)⟩,⟨Z1418,(R Z5317 u84 84),Z1418,Z1418⟩,⟨Z2225,Z5810,Z2225,Z2225⟩,⟨(R u128 Z2877 128),Z6741,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z929,(R (R Z4459 u60 60) u124 124),Z929,Z929⟩,⟨(R u29 Z1569 29),(R Z5407 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2361 109),Z5980,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,Z6870,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z7310,Z88⟩,⟨Z1175,Z4730,Z1175,Z1175⟩,⟨Z1828,(R (R Z5581 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2591 49),Z6350,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3850,Z7537,(R Z352 u103 103)⟩,⟨Z1345,Z5216,Z1345,Z1345⟩,⟨(R u109 Z2110 109),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2779,Z6524,Z2779,Z2779⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4276 u84 84),Z7720,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),(R Z5338 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2255 12),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2952,Z6773,Z2952,Z2952⟩⟩,⟨⟨(R Z983 u84 84),Z4534,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5441,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2412 109),Z6016,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u128 Z3245 128),Z7084,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z7344,(R u65 Z126 65)⟩,⟨Z1200,Z5110,Z1200,Z1200⟩,⟨Z1854,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1854,Z1854⟩,⟨(R Z2649 u60 60),Z6388,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z478,Z3883,Z7581,Z478⟩,⟨Z1374,Z5253,Z1374,Z1374⟩,⟨Z2164,Z5757,Z2164,Z2164⟩,⟨Z2809,Z6578,Z2809,Z2809⟩⟩,⟨⟨(R Z747 u16 16),Z4322,Z7789,(R Z747 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2304 45),Z5848,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2995 u124 124),Z6812,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z1001,Z4599,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5486 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2502 49),Z6134,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u128 (R Z3315 u124 124) 128),Z7112,(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,Z7183,(R u65 Z22 65)⟩,⟨Z1091,(R Z4644 u103 103),Z1091,Z1091⟩,⟨Z1762,(R (R Z5529 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u49 Z2526 49),Z6192,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,Z7496,(R u65 Z233 65)⟩,⟨Z1242,(R Z5170 u103 103),Z1242,Z1242⟩,⟨(R u70 Z1960 70),(R Z5672 u103 103),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u113 Z2720 113),Z6444,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z551,Z4183,Z7639,Z551⟩,⟨Z1404,(R (R Z5300 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2198,(R Z5790 u103 103),Z2198,Z2198⟩,⟨Z2847,Z6674,Z2847,Z2847⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4410 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1536 93),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2332 45),(R (R Z5872 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3047 u124 124),Z6839,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,Z7243,(R u1 Z44 1)⟩,⟨(R u70 Z1137 70),Z4702,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1815,(R Z5562 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2558 113),Z6254,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3813,Z7518,(R u8 Z303 8)⟩,⟨Z1322,(R (R Z5190 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u40 (R u8 Z2040 8) 40),(R (R Z5702 u60 60) u124 124),(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,⟨Z2764,Z6480,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z574 12),Z4238,Z7694,(R u12 Z574 12)⟩,⟨(R u12 Z1425 12),(R Z5322 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2235,(R (R Z5814 u60 60) u124 124),Z2235,Z2235⟩,⟨(R Z2889 u104 104),Z6752,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z933 u84 84),Z4494,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1583 93),(R Z5411 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2365 109),Z5988,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3182 u64 64),Z6876,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,Z7315,(R u1 Z92 1)⟩,⟨Z1181,(R Z5077 u84 84),Z1181,Z1181⟩,⟨Z1832,(R (R Z5595 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2605 113),Z6358,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z3866,Z7552,(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1349,Z5225,Z1349,Z1349⟩,⟨(R u109 Z2122 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2783,Z6542,Z2783,Z2783⟩⟩,⟨⟨Z671,(R (R Z4281 u84 84) u103 103),Z7727,Z671⟩,⟨(R u93 Z1486 93),(R Z5345 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2270,(R Z5833 u103 103),Z2270,Z2270⟩,⟨(R Z2967 u60 60),Z6794,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z988,(R (R Z4542 u60 60) u124 124),Z988,Z988⟩,⟨(R u128 Z1639 128),Z5463,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨Z2435,Z6024,Z2435,Z2435⟩,⟨(R u128 Z3294 128),Z7089,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,Z7349,(R u65 Z130 65)⟩,⟨(R u8 Z1204 8),(R (R Z5124 u60 60) u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1864,Z5639,Z1864,Z1864⟩,⟨(R Z2653 u60 60),Z6404,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z495,Z3939,Z7585,Z495⟩,⟨Z1381,(R Z5260 u103 103),Z1381,Z1381⟩,⟨Z2173,(R Z5763 u103 103),Z2173,Z2173⟩,⟨Z2818,Z6586,Z2818,Z2818⟩⟩,⟨⟨(R u80 Z757 80),(R Z4338 u103 103),Z7825,(R u80 Z757 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),Z5852,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,Z6816,Z2999,Z2999⟩⟩,⟨⟨Z1005,Z4608,Z1005,Z1005⟩,⟨Z1712,Z5495,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6146,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3320,Z7119,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,Z7205,(R u65 Z26 65)⟩,⟨Z1113,(R (R Z4662 u60 60) u124 124),Z1113,Z1113⟩,⟨Z1786,Z5541,Z1786,Z1786⟩,⟨(R u49 Z2530 49),Z6206,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u70 Z283 70),Z3763,Z7503,(R u70 Z283 70)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5175 u60 60) u124 124),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u70 Z1970 70),(R Z5680 u103 103),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2742,Z6452,Z2742,Z2742⟩⟩,⟨⟨Z557,Z4194,Z7653,Z557⟩,⟨Z1409,Z5306,Z1409,Z1409⟩,⟨Z2212,(R Z5795 u103 103),Z2212,Z2212⟩,⟨(R u40 Z2856 40),Z6684,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4422,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5393 u84 84) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),Z5960,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3051,Z6849,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,Z7252,(R u65 Z64 65)⟩,⟨Z1154,(R (R Z4710 u60 60) u124 124),Z1154,Z1154⟩,⟨Z1820,Z5572,Z1820,Z1820⟩,⟨(R u49 Z2577 49),Z6266,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z320,Z3823,Z7524,Z320⟩,⟨Z1330,(R Z5197 u84 84),Z1330,Z1330⟩,⟨(R u40 (R u8 Z2046 8) 40),(R (R Z5714 u60 60) u124 124),(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨Z2771,Z6496,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4243 u60 60) u124 124),Z7701,(R u12 Z581 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5328 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2239,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2239,Z2239⟩,⟨(R u113 Z2921 113),Z6760,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z958,Z4506,Z958,Z958⟩,⟨(R u93 Z1593 93),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2386 45),Z5996,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3211,Z7054,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,Z7321,(R u1 Z102 1)⟩,⟨Z1192,(R Z5083 u84 84),Z1192,Z1192⟩,⟨(R u40 Z1836 40),(R (R Z5605 u60 60) u124 124),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2615 113),Z6368,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,Z7567,(R u65 Z446 65)⟩,⟨Z1356,Z5231,Z1356,Z1356⟩,⟨Z2149,Z5746,Z2149,Z2149⟩,⟨Z2796,Z6550,Z2796,Z2796⟩⟩,⟨⟨(R u80 (R u70 Z708 70) 80),(R Z4294 u84 84),Z7748,(R u80 (R u70 Z708 70) 80)⟩,⟨(R u93 Z1490 93),(R Z5353 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z5837 u103 103),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z2979,Z6800,Z2979,Z2979⟩⟩,⟨⟨Z993,Z4550,Z993,Z993⟩,⟨(R u80 Z1649 80),(R (R Z5470 u60 60) u124 124),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2474 80),Z6116,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u128 Z3304 128),Z7093,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3689,Z7363,(R u12 (R u8 Z159 8) 12)⟩,⟨(R u8 Z1211 8),Z5141,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1868,Z5645,Z1868,Z1868⟩,⟨(R Z2675 u124 124),Z6412,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z505,Z4134,Z7612,Z505⟩,⟨Z1385,Z5271,Z1385,Z1385⟩,⟨Z2178,(R Z5767 u103 103),Z2178,Z2178⟩,⟨Z2831,Z6630,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z806 80),Z4352,Z7846,(R u80 Z806 80)⟩,⟨(R u29 Z1507 29),(R (R Z5374 u84 84) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2318 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3016,Z6822,Z3016,Z3016⟩⟩,⟨⟨Z1009,Z4619,Z1009,Z1009⟩,⟨Z1736,(R (R Z5500 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2512 113),Z6154,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3333,Z7125,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3412,Z7154,(R u1 Z7 1)⟩,⟨(R u29 Z1057 29),(R Z4635 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1752,(R (R Z5507 u60 60) u124 124),Z1752,Z1752⟩,⟨(R u113 Z2517 113),Z6170,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3716,Z7390,(R (R Z190 u72 72) u84 84)⟩,⟨(R u8 Z1218 8),(R (R Z5154 u60 60) u124 124),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u109 Z1917 109),Z5658,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6426,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z511 u76 76),Z4162,Z7621,(R Z511 u76 76)⟩,⟨Z1393,(R (R Z5282 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2184,Z5778,Z2184,Z2184⟩,⟨(R Z2838 u103 103),Z6640,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4374,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1528 93),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2323 109),Z5864,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,Z6830,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,Z7227,(R u65 Z32 65)⟩,⟨(R u70 Z1124 70),Z4680,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1799,Z5553,Z1799,Z1799⟩,⟨(R u113 Z2551 113),Z6228,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),Z3771,Z7509,(R (R u70 Z294 70) u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1996,Z5694,Z1996,Z1996⟩,⟨Z2751,Z6466,Z2751,Z2751⟩⟩,⟨⟨(R Z562 u76 76),Z4218,Z7673,(R Z562 u76 76)⟩,⟨Z1414,(R Z5313 u84 84),Z1414,Z1414⟩,⟨Z2222,Z5807,Z2222,Z2222⟩,⟨(R u128 Z2871 128),Z6735,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z907,Z4446,Z907,Z907⟩,⟨(R u29 Z1566 29),(R Z5403 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2358 109),Z5974,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6866,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,Z7307,(R u65 Z69 65)⟩,⟨Z1169,(R (R Z4723 u60 60) u124 124),Z1169,Z1169⟩,⟨(R u40 Z1825 40),(R (R Z5578 u60 60) u124 124),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2588 49),Z6280,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3845,Z7533,(R (R Z349 u72 72) u103 103)⟩,⟨Z1342,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1342,Z1342⟩,⟨Z2083,(R Z5725 u103 103),Z2083,Z2083⟩,⟨Z2776,Z6512,Z2776,Z2776⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4254 u84 84),Z7715,(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1468 29),(R Z5335 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2246 12),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u113 Z2939 113),Z6768,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z980,(R Z4523 u103 103),Z980,Z980⟩,⟨(R Z1627 u16 16),Z5426,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2398 45),Z6010,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3237,Z7066,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,Z7337,(R u65 Z117 65)⟩,⟨Z1197,Z5097,Z1197,Z1197⟩,⟨Z1848,Z5621,Z1848,Z1848⟩,⟨Z2640,Z6382,Z2640,Z2640⟩⟩,⟨⟨(R u12 Z471 12),Z3880,Z7575,(R u12 Z471 12)⟩,⟨Z1368,Z5248,Z1368,Z1368⟩,⟨Z2158,Z5752,Z2158,Z2158⟩,⟨Z2805,Z6564,Z2805,Z2805⟩⟩,⟨⟨(R u70 Z715 70),(R (R (R Z4304 u60 60) u84 84) u124 124),Z7778,(R u70 Z715 70)⟩,⟨(R u93 Z1495 93),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2300 45),(R (R Z5844 u60 60) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2992,Z6807,Z2992,Z2992⟩⟩,⟨⟨Z998,(R Z4589 u103 103),Z998,Z998⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5482 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),Z6128,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u128 (R Z3312 u124 124) 128),Z7107,(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,Z7176,(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1759,(R Z5524 u103 103),Z1759,Z1759⟩,⟨(R u49 Z2523 49),Z6186,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3733,Z7492,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1229,(R Z5167 u103 103),Z1229,Z1229⟩,⟨(R u40 Z1938 40),Z5667,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2713 113),Z6434,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4175,Z7636,(R u12 Z522 12)⟩,⟨Z1400,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1400,Z1400⟩,⟨Z2188,(R (R Z5786 u60 60) u124 124),Z2188,Z2188⟩,⟨(R u40 Z2843 40),Z6660,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z830,Z4402,Z830,Z830⟩,⟨(R u93 Z1533 93),(R Z5383 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2328 109),Z5868,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3044,Z6835,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,Z7239,(R u1 Z38 1)⟩,⟨(R u70 Z1133 70),(R (R Z4698 u60 60) u124 124),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z1812 u103 103),(R Z5559 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2555 113),Z6248,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u70 Z298 70),Z3799,Z7515,(R u70 Z298 70)⟩,⟨Z1307,Z5185,Z1307,Z1307⟩,⟨(R u40 (R u8 Z2037 8) 40),(R (R Z5699 u60 60) u124 124),(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,⟨Z2758,Z6474,Z2758,Z2758⟩⟩,⟨⟨(R u12 Z568 12),Z4232,Z7688,(R u12 Z568 12)⟩,⟨(R u12 Z1419 12),(R Z5318 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2229,(R (R Z5811 u60 60) u124 124),Z2229,Z2229⟩,⟨Z2879,Z6742,Z2879,Z2879⟩⟩,⟨⟨(R Z930 u84 84),Z4467,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1580 93),(R Z5408 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2362 109),Z5982,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3179 u64 64),Z6871,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3594,Z7311,(R u1 Z89 1)⟩,⟨Z1177,Z5067,Z1177,Z1177⟩,⟨(R u40 Z1829 40),(R (R Z5584 u60 60) u124 124),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2602 113),Z6352,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z3854,Z7546,(R u40 (R u8 Z360 8) 40)⟩,⟨Z1346,Z5217,Z1346,Z1346⟩,⟨(R u109 Z2115 109),(R Z5730 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2780,Z6528,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4277 u84 84),Z7721,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1483 29),(R Z5339 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2260 12),(R Z5830 u103 103),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2956,Z6774,Z2956,Z2956⟩⟩,⟨⟨(R Z984 u84 84),Z4536,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5459,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2420 109),Z6018,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3263,Z7085,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,Z7346,(R u65 Z127 65)⟩,⟨Z1201,(R (R Z5112 u60 60) u124 124),Z1201,Z1201⟩,⟨Z1858,(R Z5631 u103 103),Z1858,Z1858⟩,⟨(R Z2650 u60 60),Z6392,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z484,Z3884,Z7582,Z484⟩,⟨Z1376,Z5254,Z1376,Z1376⟩,⟨Z2165,(R (R Z5758 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2810,Z6580,Z2810,Z2810⟩⟩,⟨⟨(R Z748 u16 16),Z4326,Z7818,(R Z748 u16 16)⟩,⟨(R u93 Z1499 93),(R Z5366 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2305 45),Z5849,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2996 u124 124),Z6813,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z1002,Z4602,Z1002,Z1002⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5490,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z6136,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 (R Z3316 u124 124) 128),Z7114,(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,Z7202,(R u65 Z23 65)⟩,⟨Z1095,(R Z4646 u103 103),Z1095,Z1095⟩,⟨Z1763,Z5537,Z1763,Z1763⟩,⟨(R u49 Z2527 49),Z6196,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3759,Z7498,(R u65 Z239 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5171 u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1967,Z5674,Z1967,Z1967⟩,⟨(R u113 Z2726 113),Z6449,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z554,Z4186,Z7640,Z554⟩,⟨Z1406,Z5302,Z1406,Z1406⟩,⟨Z2199,(R Z5791 u103 103),Z2199,Z2199⟩,⟨(R u40 Z2850 40),Z6676,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4411 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1552,(R Z5389 u84 84),Z1552,Z1552⟩,⟨(R u45 Z2333 45),Z5874,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3048 u124 124),Z6841,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3512,Z7244,(R u1 Z45 1)⟩,⟨(R u70 Z1140 70),Z4706,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1817 u103 103),(R (R (R Z5563 u60 60) u103 103) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2574,Z6256,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z308 8),Z3818,Z7519,(R u8 Z308 8)⟩,⟨Z1323,(R (R Z5191 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u40 (R u8 Z2043 8) 40),(R (R Z5705 u60 60) u124 124),(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,⟨Z2768,Z6484,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z575 12),Z4239,Z7695,(R u12 Z575 12)⟩,⟨(R u12 Z1427 12),(R Z5323 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2236,(R (R Z5815 u60 60) u124 124),Z2236,Z2236⟩,⟨(R u49 Z2895 49),Z6753,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z936,Z4498,Z936,Z936⟩,⟨(R u93 Z1590 93),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),Z5990,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3183,Z7039,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,Z7316,(R u1 Z99 1)⟩,⟨Z1184,(R Z5078 u84 84),Z1184,Z1184⟩,⟨Z1833,(R Z5600 u103 103),Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z6360,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3868,Z7554,(R u1 Z408 1)⟩,⟨Z1353,(R Z5227 u103 103),Z1353,Z1353⟩,⟨(R u109 Z2128 109),Z5742,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2785,Z6544,Z2785,Z2785⟩⟩,⟨⟨(R (R Z692 u6 6) u16 16),(R (R Z4282 u84 84) u103 103),Z7728,(R (R Z692 u6 6) u16 16)⟩,⟨(R u93 Z1487 93),(R Z5346 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2273,(R Z5834 u103 103),Z2273,Z2273⟩,⟨(R Z2968 u60 60),Z6795,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z990,(R (R Z4543 u60 60) u124 124),Z990,Z990⟩,⟨(R u80 Z1640 80),Z5464,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6106,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 Z3298 128),Z7090,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨Z139,Z3647,Z7350,Z139⟩,⟨Z1205,Z5132,Z1205,Z1205⟩,⟨(R Z1865 u104 104),(R (R Z5640 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2654 u60 60),Z6406,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z502,(R (R Z3963 u60 60) u124 124),Z7586,Z502⟩,⟨Z1382,Z5263,Z1382,Z1382⟩,⟨Z2174,(R Z5764 u103 103),Z2174,Z2174⟩,⟨Z2820,Z6588,Z2820,Z2820⟩⟩,⟨⟨(R u80 Z759 80),Z4342,Z7833,(R u80 Z759 80)⟩,⟨(R u29 Z1504 29),(R Z5371 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2315 109),Z5853,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3011,Z6818,Z3011,Z3011⟩⟩,⟨⟨Z1006,(R (R Z4610 u60 60) u124 124),Z1006,Z1006⟩,⟨Z1733,(R (R Z5496 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u113 Z2509 113),Z6148,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3326,Z7121,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,Z7206,(R u65 Z27 65)⟩,⟨(R Z1116 u6 6),(R (R Z4663 u60 60) u124 124),(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1787,(R Z5543 u103 103),Z1787,Z1787⟩,⟨(R u49 Z2531 49),Z6212,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u70 Z290 70),Z3764,Z7505,(R u70 Z290 70)⟩,⟨Z1254,Z5176,Z1254,Z1254⟩,⟨(R Z1971 u104 104),(R Z5681 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2743,Z6454,Z2743,Z2743⟩⟩,⟨⟨Z558,Z4198,Z7654,Z558⟩,⟨Z1410,(R (R Z5307 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2217,Z5798,Z2217,Z2217⟩,⟨(R u40 Z2859 40),Z6692,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4426,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2338 45),Z5962,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3105,Z6850,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,Z7258,(R u65 Z65 65)⟩,⟨Z1155,(R (R Z4711 u60 60) u124 124),Z1155,Z1155⟩,⟨Z1821,Z5573,Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6272,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z340,Z3824,Z7525,Z340⟩,⟨Z1335,(R Z5198 u84 84),Z1335,Z1335⟩,⟨(R u40 (R u8 Z2048 8) 40),Z5720,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨Z2772,Z6500,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z585 12),Z4246,Z7702,(R u12 Z585 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5329 u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2240,(R Z5821 u103 103),Z2240,Z2240⟩,⟨(R u113 Z2927 113),Z6761,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z959,Z4510,Z959,Z959⟩,⟨(R u93 Z1594 93),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2394 45),Z6002,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3229,Z7056,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,Z7326,(R u1 Z103 1)⟩,⟨Z1193,(R Z5084 u84 84),Z1193,Z1193⟩,⟨(R u40 Z1837 40),Z5610,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2616 113),Z6374,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3876,Z7569,(R u65 Z447 65)⟩,⟨Z1357,(R (R Z5232 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2150,(R (R Z5747 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2797,Z6552,Z2797,Z2797⟩⟩,⟨⟨(R u80 Z709 80),(R Z4296 u84 84),Z7749,(R u80 Z709 80)⟩,⟨(R u93 Z1491 93),(R (R Z5355 u84 84) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5839,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2982,Z6801,Z2982,Z2982⟩⟩,⟨⟨Z994,Z4551,Z994,Z994⟩,⟨(R u128 Z1650 128),Z5472,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6118,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3305 128),Z7095,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3691,Z7364,(R u8 Z160 8)⟩,⟨(R u8 Z1213 8),Z5144,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z1869 u104 104),(R (R Z5647 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6414,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4138,Z7613,(R Z506 u76 76)⟩,⟨Z1388,(R (R Z5274 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2179,Z5769,Z2179,Z2179⟩,⟨(R Z2834 u103 103),Z6632,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 Z807 80),Z4354,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1508 29),(R Z5375 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),Z5859,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3017,Z6823,Z3017,Z3017⟩⟩,⟨⟨Z1010,(R Z4623 u103 103),Z1010,Z1010⟩,⟨Z1737,Z5501,Z1737,Z1737⟩,⟨(R u113 Z2513 113),Z6156,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3337,Z7126,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3432,Z7156,(R u1 Z11 1)⟩,⟨(R u93 Z1070 93),(R Z4636 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1753,Z5508,Z1753,Z1753⟩,⟨(R u113 Z2519 113),Z6180,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3719,Z7489,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1219,Z5159,Z1219,Z1219⟩,⟨(R Z1920 u103 103),(R (R Z5660 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),Z6428,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z4163,Z7625,Z512⟩,⟨Z1394,(R Z5286 u103 103),Z1394,Z1394⟩,⟨Z2185,(R (R Z5780 u60 60) u124 124),Z2185,Z2185⟩,⟨(R Z2839 u103 103),Z6644,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4378,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1530 93),(R Z5380 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2324 109),Z5865,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3041,Z6832,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z7231,(R u65 Z34 65)⟩,⟨(R u70 Z1127 70),(R (R Z4682 u60 60) u124 124),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1800,Z5554,Z1800,Z1800⟩,⟨(R u113 Z2552 113),Z6238,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u72 72),Z3773,Z7510,(R (R u70 Z295 70) u72 72)⟩,⟨(R u93 Z1292 93),Z5182,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2032 40),(R (R Z5695 u60 60) u124 124),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2754,Z6468,Z2754,Z2754⟩⟩,⟨⟨(R Z563 u76 76),(R Z4222 u103 103),Z7674,(R Z563 u76 76)⟩,⟨Z1415,(R Z5314 u84 84),Z1415,Z1415⟩,⟨Z2223,(R (R Z5808 u60 60) u124 124),Z2223,Z2223⟩,⟨Z2873,Z6736,Z2873,Z2873⟩⟩,⟨⟨Z926,Z4450,Z926,Z926⟩,⟨(R u29 Z1567 29),(R Z5404 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2359 109),Z5976,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6867,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,Z7308,(R u65 Z70 65)⟩,⟨Z1172,(R (R Z4726 u60 60) u124 124),Z1172,Z1172⟩,⟨Z1826,Z5579,Z1826,Z1826⟩,⟨(R u49 Z2589 49),Z6286,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3847,Z7534,(R (R Z350 u72 72) u103 103)⟩,⟨Z1343,Z5208,Z1343,Z1343⟩,⟨(R u45 Z2084 45),(R Z5727 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2777,Z6516,Z2777,Z2777⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4270 u84 84),Z7716,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),(R Z5336 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2249 12),(R Z5827 u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2942,Z6770,Z2942,Z2942⟩⟩,⟨⟨Z981,Z4527,Z981,Z981⟩,⟨(R Z1628 u64 64),(R (R Z5428 u60 60) u124 124),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2409 109),Z6012,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 Z3242 128),Z7082,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,Z7341,(R u65 Z118 65)⟩,⟨Z1198,(R (R Z5099 u60 60) u124 124),Z1198,Z1198⟩,⟨Z1852,(R Z5626 u103 103),Z1852,Z1852⟩,⟨Z2644,Z6384,Z2644,Z2644⟩⟩,⟨⟨(R u12 Z472 12),Z3881,Z7576,(R u12 Z472 12)⟩,⟨Z1369,Z5249,Z1369,Z1369⟩,⟨Z2159,(R Z5753 u103 103),Z2159,Z2159⟩,⟨Z2807,Z6574,Z2807,Z2807⟩⟩,⟨⟨Z724,(R Z4306 u84 84),Z7780,Z724⟩,⟨(R u93 Z1496 93),(R Z5363 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2301 45),Z5846,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2993 u124 124),Z6808,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z999,(R Z4591 u103 103),Z999,Z999⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5483 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2499 49),Z6130,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z7109,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,Z7177,(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1760,Z5526,Z1760,Z1760⟩,⟨(R u49 Z2524 49),Z6188,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3735,Z7494,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1231,(R Z5168 u103 103),Z1231,Z1231⟩,⟨Z1956,(R (R Z5669 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z6436,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z531,(R (R Z4178 u60 60) u124 124),Z7637,Z531⟩,⟨Z1401,(R (R Z5295 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2189,(R (R Z5787 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2844,Z6664,Z2844,Z2844⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4404,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),(R Z5385 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2329,(R (R Z5869 u60 60) u124 124),Z2329,Z2329⟩,⟨Z3045,Z6836,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,Z7241,(R u1 Z39 1)⟩,⟨Z1134,(R (R Z4699 u60 60) u124 124),Z1134,Z1134⟩,⟨(R Z1813 u103 103),(R Z5560 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2556 113),Z6250,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u72 72),Z3810,Z7516,(R (R u70 Z299 70) u72 72)⟩,⟨Z1316,Z5186,Z1316,Z1316⟩,⟨(R u40 Z2038 40),Z5700,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2760,Z6476,Z2760,Z2760⟩⟩,⟨⟨(R u12 Z569 12),Z4234,Z7690,(R u12 Z569 12)⟩,⟨(R u12 Z1421 12),(R (R Z5319 u84 84) u103 103),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2230,Z5812,Z2230,Z2230⟩,⟨(R u128 Z2881 128),Z6743,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R Z931 u84 84),Z4470,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1581 93),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),Z5984,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3180 u64 64),Z6872,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,Z7313,(R u1 Z90 1)⟩,⟨Z1179,(R (R Z5070 u60 60) u124 124),Z1179,Z1179⟩,⟨(R u40 Z1830 40),(R (R Z5585 u60 60) u124 124),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2603 113),Z6354,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z3855,Z7547,(R u40 (R u8 Z363 8) 40)⟩,⟨Z1347,(R (R Z5219 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z5734,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2781,Z6534,Z2781,Z2781⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4278 u84 84),Z7724,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5342 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2263 u60 60),(R Z5831 u103 103),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2963,Z6777,Z2963,Z2963⟩⟩,⟨⟨(R Z985 u84 84),Z4538,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5461 u60 60) u124 124),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2421 109),Z6020,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3292 128),Z7086,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,Z7347,(R u65 Z128 65)⟩,⟨Z1202,Z5116,Z1202,Z1202⟩,⟨Z1859,Z5633,Z1859,Z1859⟩,⟨Z2651,Z6396,Z2651,Z2651⟩⟩,⟨⟨Z491,Z3885,Z7583,Z491⟩,⟨Z1378,(R (R Z5255 u60 60) u124 124),Z1378,Z1378⟩,⟨Z2170,(R Z5761 u103 103),Z2170,Z2170⟩,⟨Z2815,Z6582,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z755 80),Z4327,Z7820,(R u80 Z755 80)⟩,⟨(R u29 Z1501 29),(R Z5368 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2312 45),(R (R Z5850 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2997,Z6814,Z2997,Z2997⟩⟩,⟨⟨Z1003,Z4604,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5491 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6142,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3318,Z7116,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,Z7203,(R u65 Z24 65)⟩,⟨Z1102,(R Z4647 u103 103),Z1102,Z1102⟩,⟨Z1765,Z5538,Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z6198,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u70 Z281 70),Z3760,Z7501,(R u70 Z281 70)⟩,⟨(R Z1251 u72 72),Z5173,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u70 Z1968 70),Z5675,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2731,Z6450,Z2731,Z2731⟩⟩,⟨⟨Z555,Z4187,Z7641,Z555⟩,⟨Z1407,(R (R Z5304 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2209,(R Z5792 u103 103),Z2209,Z2209⟩,⟨(R u40 Z2852 40),Z6680,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4414,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,(R (R Z5391 u84 84) u103 103),Z1553,Z1553⟩,⟨(R u45 Z2335 45),Z5938,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3049 u124 124),Z6842,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3527,Z7245,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1143,Z4708,Z1143,Z1143⟩,⟨Z1818,(R Z5564 u103 103),Z1818,Z1818⟩,⟨Z2575,Z6258,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z309 8),Z3820,Z7520,(R u8 Z309 8)⟩,⟨Z1327,Z5192,Z1327,Z1327⟩,⟨(R u40 Z2044 40),Z5707,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2769,Z6486,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4241 u60 60) u124 124),Z7698,(R u12 Z579 12)⟩,⟨(R u12 Z1430 12),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2237,(R Z5817 u103 103),Z2237,Z2237⟩,⟨(R u49 Z2902 49),Z6757,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z941,(R (R Z4502 u60 60) u124 124),Z941,Z941⟩,⟨(R u93 Z1591 93),(R Z5413 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2384 45),Z5992,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 Z3195 128),Z7042,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,Z7318,(R u1 Z100 1)⟩,⟨Z1186,(R Z5081 u84 84),Z1186,Z1186⟩,⟨Z1834,Z5601,Z1834,Z1834⟩,⟨(R u113 Z2613 113),Z6364,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,Z7555,(R u65 Z434 65)⟩,⟨Z1354,Z5229,Z1354,Z1354⟩,⟨Z2133,(R (R Z5744 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2787,Z6546,Z2787,Z2787⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4284 u84 84) u103 103),Z7734,(R Z694 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5347 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2279,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2279,Z2279⟩,⟨(R Z2970 u60 60),Z6796,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z991,Z4546,Z991,Z991⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5465 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u80 Z2468 80),Z6108,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u128 Z3299 128),Z7091,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z7351,Z141⟩,⟨(R u8 Z1207 8),Z5133,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z1866 u104 104),Z5642,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2660,Z6408,Z2660,Z2660⟩⟩,⟨⟨Z503,Z4122,Z7598,Z503⟩,⟨Z1383,(R (R Z5265 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2176,(R (R (R Z5765 u60 60) u103 103) u124 124),Z2176,Z2176⟩,⟨Z2822,Z6592,Z2822,Z2822⟩⟩,⟨⟨Z767,Z4346,Z7835,Z767⟩,⟨(R u29 Z1505 29),(R Z5372 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3012,Z6819,Z3012,Z3012⟩⟩,⟨⟨Z1007,(R (R Z4611 u60 60) u124 124),Z1007,Z1007⟩,⟨Z1734,Z5498,Z1734,Z1734⟩,⟨(R u113 Z2510 113),Z6150,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3328,Z7122,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,Z7208,(R u65 Z28 65)⟩,⟨Z1117,Z4666,Z1117,Z1117⟩,⟨Z1788,Z5544,Z1788,Z1788⟩,⟨(R u49 Z2532 49),Z6216,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u70 Z291 70),Z3765,Z7506,(R u70 Z291 70)⟩,⟨(R u29 Z1255 29),Z5177,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z1983 40),(R Z5682 u103 103),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2748,Z6456,Z2748,Z2748⟩⟩,⟨⟨(R Z559 u76 76),Z4206,Z7658,(R Z559 u76 76)⟩,⟨Z1411,(R (R Z5310 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2218,Z5803,Z2218,Z2218⟩,⟨Z2867,Z6696,Z2867,Z2867⟩⟩,⟨⟨Z883,(R Z4440 u103 103),Z883,Z883⟩,⟨(R u29 Z1557 29),(R Z5398 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2339 45),Z5964,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6863,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3540,Z7274,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1158,Z4714,Z1158,Z1158⟩,⟨Z1822,(R (R Z5574 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z6274,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z343,Z3830,Z7526,Z343⟩,⟨Z1336,(R (R Z5200 u84 84) u103 103),Z1336,Z1336⟩,⟨(R u40 (R u8 Z2049 8) 40),(R (R Z5722 u60 60) u124 124),(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨Z2773,Z6506,Z2773,Z2773⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4247,Z7703,(R (R u12 Z586 12) u16 16)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5330 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2241,(R Z5822 u103 103),Z2241,Z2241⟩,⟨(R u113 Z2928 113),Z6765,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z960,Z4511,Z960,Z960⟩,⟨(R u93 Z1595 93),(R Z5417 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2395 45),Z6004,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3232 u64 64),Z7057,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,Z7332,(R u1 Z104 1)⟩,⟨Z1194,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1194,Z1194⟩,⟨Z1838,Z5612,Z1838,Z1838⟩,⟨(R u113 Z2617 113),Z6376,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3877,Z7571,(R u65 Z452 65)⟩,⟨Z1358,Z5233,Z1358,Z1358⟩,⟨Z2151,Z5748,Z2151,Z2151⟩,⟨Z2801,Z6554,Z2801,Z2801⟩⟩,⟨⟨(R u80 Z710 80),(R Z4298 u84 84),Z7754,(R u80 Z710 80)⟩,⟨(R u93 Z1492 93),(R Z5357 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z5840 u60 60) u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z2989,Z6802,Z2989,Z2989⟩⟩,⟨⟨Z995,(R (R Z4577 u60 60) u124 124),Z995,Z995⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5476,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6120,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 Z3306 128),Z7096,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3708,Z7377,(R u12 Z161 12)⟩,⟨(R u8 Z1215 8),(R (R Z5145 u60 60) u124 124),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1870 u104 104),(R (R Z5650 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2677 u84 84),Z6416,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z507 u76 76),Z4146,Z7614,(R Z507 u76 76)⟩,⟨Z1389,(R Z5277 u103 103),Z1389,Z1389⟩,⟨Z2180,(R (R Z5771 u60 60) u124 124),Z2180,Z2180⟩,⟨Z2835,Z6634,Z2835,Z2835⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4358 u60 60) u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1509 29),(R Z5376 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2320 109),(R (R Z5860 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3018,Z6825,Z3018,Z3018⟩⟩,⟨⟨Z1014,(R Z4627 u103 103),Z1014,Z1014⟩,⟨Z1749,Z5502,Z1749,Z1749⟩,⟨(R u113 Z2514 113),Z6160,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3339,Z7132,Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35066 ok35066)
