import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s38301 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 9150503880653881835548) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323595) (lf 698139315632504846) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 936838891976294414) (lf 15906726091) (lf 15906726091))) (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 17047027838) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 1130531060825522212) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641320629) (lf 1071938082557329428) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 46731190509587) (lf 13087703092) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564843) (lf 109963242962996) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 140754334302278) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 1071971071530221604) (lf 1024123) (lf 1024123))) (node (node (lf 10478164998020038606868) (lf 116561319460942) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630279) (lf 1135019264605536332) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 1153012773199069192) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 1071971073677705284) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335435) (lf 3342681) (lf 1335435) (lf 1335435)) (node (lf 1342130965958639626) (lf 819741998834958366) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8707800064226900869260) (lf 1062934733740933134) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 9002902898769591320590) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624500363) (lf 10603749406) (lf 13624500363) (lf 13624500363)) (node (lf 9002857885867424759956) (lf 918833291573428276) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 1130534359494672422) (lf 122609976533143) (lf 122609976533143)) (node (lf 9298276040563618382004) (lf 936849887629606934) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14295670933) (lf 13423370312) (lf 14295670933) (lf 14295670933)) (node (lf 16980091061) (lf 112162400469046) (lf 16980091061) (lf 16980091061)) (node (lf 6510338127) (lf 138004547862616) (lf 6510338127) (lf 6510338127)) (node (lf 9445872513900345131228) (lf 882796792335859750) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14966841503) (lf 1144030862041055299) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 738675560167014408) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 1044949471886901256) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 1071971073811923014) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3228003) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763674252) (lf 9298275992726942973982) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15034097864) (lf 138002669142036) (lf 15034097864) (lf 15034097864)) (node (lf 1144045712696983726) (lf 7305586274501646270484) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828892453707914) (lf 1376419) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12819292327) (lf 16912842876) (lf 12819292327) (lf 12819292327)) (node (lf 12691900407449987498056) (lf 1130512371275055172) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 17114652887) (lf 1044917583902081046) (lf 17114652887) (lf 17114652887))) (node (node (lf 14429642899) (lf 16643981379) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 138551887888456) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 1099008061853302892) (lf 1843297) (lf 1843297)) (node (lf 141304359002361) (lf 1153051258119880742) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1315079680977813508) (lf 9297870667660967264284) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 128107132035271) (lf 1062934733338279944) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 1152999579327774732) (lf 7449927719) (lf 7449927719)) (node (lf 3391797) (lf 129756331606104) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (node (lf 3691421747) (lf 12080971828) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1130531059885998102) (lf 48933972254741) (lf 48933972254741)) (node (lf 1990835) (lf 828743701202665492) (lf 1990835) (lf 1990835))) (node (node (lf 783713206178758790) (lf 112161730093132) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 136901614280873) (lf 1425486) (lf 136901614280873) (lf 136901614280873)) (node (lf 2056415) (lf 140750642962500) (lf 2056415) (lf 2056415)) (node (lf 1693419988130267192) (lf 936849888569131044) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 1515671) (lf 1135017070347386952) (lf 1515671) (lf 1515671)) (node (lf 97926681115941660810297348) (lf 123159530176596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827459) (lf 7305550239107557474312) (lf 827459) (lf 827459)) (node (lf 3293443) (lf 140751448506424) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 1135002774078980124) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 882790748511567884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835915977) (lf 1044949472155336716) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293509) (lf 140753326932056) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286739) (lf 3539279) (lf 286739) (lf 286739)) (node (lf 128104447402121) (lf 9298113862040845713436) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871693) (lf 747682759824424974) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 7305739393590442262542) (lf 15772246187) (lf 15772246187))) (node (node (lf 11342520453) (lf 10940022812) (lf 11342520453) (lf 11342520453)) (node (lf 134702322573477) (lf 1135017068535447624) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106587207) (lf 1130537657895387172) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028069) (lf 1153049057888632852) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46732801122309) (lf 1008905279020490804) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466523) (lf 117659824472116) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 138004280246376) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 1062939679261392932) (lf 2089211) (lf 2089211))) (node (node (lf 103914386137229) (lf 136352529055822) (lf 103914386137229) (lf 103914386137229)) (node (lf 98530627489893313900199942) (lf 9372081008709192351820) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8929278100447367282850) (lf 7305793433487435923464) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162391) (lf 1062957271447437380) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3473755) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 116558836432926) (lf 11745452171) (lf 11745452171)) (node (lf 61028197556295) (lf 140754333843470) (lf 61028197556295) (lf 61028197556295)) (node (lf 1067481769849749676) (lf 1071971070053826574) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1946263557) (lf 86866653634590) (lf 1946263557) (lf 1946263557)) (node (lf 1499191) (lf 1135006073687605300) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 1130511270958104632) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114800371) (lf 936856484699471894) (lf 17114800371) (lf 17114800371))) (node (node (lf 117110136283269) (lf 1335374) (lf 117110136283269) (lf 117110136283269)) (node (lf 1135011022027194524) (lf 123157516910646) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 8523604055) (lf 17181139032) (lf 8523604055) (lf 8523604055)) (node (lf 9335178535360133824700) (lf 936857585284857894) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1843359) (lf 1135024762163740739) (lf 1843359) (lf 1843359)) (node (lf 48933166964745) (lf 828747552714588168) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443613413) (lf 140751448113160) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 1062958370959065158) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3260777) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971431) (lf 1409192) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430150867) (lf 1062934734143586324) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983726) (lf 9002686729286012026900) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2080497675) (lf 112163273637964) (lf 2080497675) (lf 2080497675)) (node (lf 66524279136309) (lf 954875282731991116) (lf 66524279136309) (lf 66524279136309)) (node (lf 761931) (lf 107758045659163) (lf 761931) (lf 761931)) (node (lf 1144050661036179670) (lf 8707908120375079010326) (lf 1144050661036179670) (lf 1144050661036179670))) (node (node (lf 12282159239) (lf 16913031292) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 117661435084876) (lf 1614019) (lf 1614019)) (node (lf 193520556818524) (lf 1130537662861443182) (lf 193520556818524) (lf 193520556818524)) (node (lf 1157564759124410592) (lf 8707746009480191049784) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 10773348927598900822020) (lf 810742501396086812) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912455598217) (lf 1098963530357309448) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 936838891842076684) (lf 15638257863) (lf 15638257863)) (node (lf 3178809) (lf 1062977069367787624) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (node (lf 12282388627) (lf 1135006073419169844) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 140747891458070) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329415221) (lf 1153029266679037972) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 106505) (lf 123156845822019) (lf 106505) (lf 106505)) (node (lf 516157) (lf 16644423800) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 138002669551686) (lf 1728667) (lf 1728667)) (node (lf 17249018101) (lf 8560172045895129923620) (lf 17249018101) (lf 17249018101))) (node (node (lf 12416360585) (lf 954875276826345539) (lf 12416360585) (lf 12416360585)) (node (lf 112713432342661) (lf 123159664394326) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 9002650693891923230728) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3449251) (lf 1153049060304551992) (lf 3449251) (lf 3449251))) (node (node (lf 10847144912192639614982) (lf 7896026204447548293148) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1053954476615417994) (lf 114359612309516) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835899561) (lf 1062926485121859596) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260743) (lf 1153055660595642472) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 128105521160329) (lf 819747501761806366) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306960662733) (lf 1130511268139532302) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792478797) (lf 7305793436785970806798) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1138699) (lf 918841536836894748) (lf 1138699) (lf 1138699)) (node (lf 134702591025317) (lf 1117009267095699540) (lf 134702591025317) (lf 134702591025317)) (node (lf 12617996333166656897094) (lf 891803996086911014) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 136905641205941) (lf 738672808166719510) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12147925139) (lf 900819991971561526) (lf 12147925139) (lf 12147925139)) (node (lf 2056347) (lf 139650057355316) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 138004682899566) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675347548) (lf 1153051257985663012) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551816850382935736334) (lf 963886874261880899) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 127008023060679) (lf 137998775836694) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 1153029265873731592) (lf 7047258181) (lf 7047258181)) (node (lf 3326231) (lf 1153049061109858372) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 138549069316126) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920480632667160590) (lf 1130493676355878932) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1957999) (lf 140747018534926) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835723) (lf 1008893184392585246) (lf 112711552835723) (lf 112711552835723)) (node (lf 11437260579666835947542) (lf 963870387358842934) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 66526426882121) (lf 138001058037816) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114800343) (lf 891795195497594902) (lf 17114800343) (lf 17114800343))) (node (node (lf 30238650327047) (lf 14227767363) (lf 30238650327047) (lf 30238650327047)) (node (lf 12819292335) (lf 7896125297933001785398) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 1130533264412213352) (lf 8523603999) (lf 8523603999)) (node (lf 1720444884831944766) (lf 1153030367398641702) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 319523) (lf 1135030264486920288) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 891797947497889800) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 9003056017858387312648) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 8781695123058330501190) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3375473) (lf 13221798021) (lf 13221798021)) (node (lf 131404458745999) (lf 100067236446262) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 1130493676490096662) (lf 14430134419) (lf 14430134419)) (node (lf 893033) (lf 738671708655091732) (lf 893033) (lf 893033))) (node (node (lf 43432789794823) (lf 123158389915744) (lf 43432789794823) (lf 43432789794823)) (node (lf 171531867463732) (lf 116559775957070) (lf 171531867463732) (lf 171531867463732)) (node (lf 104576584825608356753915930) (lf 1044942876092203076) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050660230742198) (lf 1153052356557783062) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 118209782145171) (lf 17047249022) (lf 118209782145171) (lf 118209782145171)) (node (lf 1613893) (lf 139651667968076) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 140754334679156) (lf 15101321425) (lf 15101321425)) (node (lf 141304291852512) (lf 8560181064089500958776) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 99517145063557) (lf 954857689472204828) (lf 99517145063557) (lf 99517145063557)) (node (lf 936859236700815496) (lf 698136016963354636) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911015) (lf 1153022669072302092) (lf 16040911015) (lf 16040911015)) (node (lf 3326265) (lf 1071986467645800556) (lf 3326265) (lf 3326265)))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 13423149128) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 1130511269615927332) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329300533) (lf 9002902902068126203924) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3422740499) (lf 1425571) (lf 3422740499) (lf 3422740499)) (node (lf 1007679) (lf 954873083842953288) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 1130531063107223622) (lf 1810525) (lf 1810525)) (node (lf 17249018041) (lf 891802892078989348) (lf 17249018041) (lf 17249018041))) (node (node (lf 253979) (lf 1008918473160097859) (lf 253979) (lf 253979)) (node (lf 125908377247941) (lf 136354475212896) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 1153003977105915912) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 936857587298123844) (lf 3178761) (lf 3178761))) (node (node (lf 100616656707719) (lf 10469621788) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551710733) (lf 1130531059214909452) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117020816129425576) (lf 1153052355886694412) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3457353)))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 1204359) (lf 1204359)) (node (lf 8560118005452542083208) (lf 1116988375703683102) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 121509793800333) (lf 114358739755022) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 1153029266276384782) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 1008913529384468508) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460757) (lf 1425580) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134471) (lf 137999850078246) (lf 14430134471) (lf 14430134471)) (node (lf 139104664330421) (lf 936839992024809494) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12147990677) (lf 1144014369366499382) (lf 12147990677) (lf 12147990677)) (node (lf 8389107765) (lf 8265096207105371308084) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 127553751547992) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719069) (lf 828753596807315494) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86441664369572064459407374) (lf 1117009263874179139) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1035937878814244998) (lf 698139315229851656) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693605) (lf 8781541966586139164680) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 1153055658179723332) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884109) (lf 9298077834343338311710) (lf 130304812884109) (lf 130304812884109)) (node (lf 123159329734856) (lf 1130511268542185492) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826438291535) (lf 1153052356020912142) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552966797) (lf 1135014319085289502) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639143) (lf 14228488276) (lf 12416639143) (lf 12416639143)) (node (lf 66526963769417) (lf 1130534360702631992) (lf 66526963769417) (lf 66526963769417)) (node (lf 16711868599) (lf 1153030366324899862) (lf 16711868599) (lf 16711868599))) (node (node (lf 10256777031044682629126) (lf 15033720928) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17114325167) (lf 116561655005256) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 140753058881640) (lf 17114587351) (lf 17114587351)) (node (lf 17249067199) (lf 140751448358950) (lf 17249067199) (lf 17249067199))) (node (node (lf 1368227) (lf 1144052852273938499) (lf 1368227) (lf 1368227)) (node (lf 12101532535098123534344) (lf 85221278679048) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449944167) (lf 1153055654153191432) (lf 7449944167) (lf 7449944167)) (node (lf 3260711) (lf 1153051260267364422) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543577607) (lf 3359091) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260750) (lf 11678318670) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972369477) (lf 1130512368188047382) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007283) (lf 747678907909849108) (lf 2007283) (lf 2007283))) (node (node (lf 86871016292486) (lf 1409187) (lf 86871016292486) (lf 86871016292486)) (node (lf 12416639145) (lf 954862088726675508) (lf 12416639145) (lf 12416639145)) (node (lf 2056413) (lf 1071964473856475204) (lf 2056413) (lf 2056413)) (node (lf 66528306077753) (lf 747687704002871332) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237141) (lf 963880282359513160) (lf 1237141) (lf 1237141)) (node (lf 46734412128261) (lf 16643981390) (lf 46734412128261) (lf 46734412128261)) (node (lf 17248821457) (lf 630578720528236552) (lf 17248821457) (lf 17248821457)) (node (lf 3195139) (lf 114361558040632) (lf 3195139) (lf 3195139))) (node (node (lf 125906229502117) (lf 1144008873822109724) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 738675560435449868) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1153029266142167052) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 140753864622196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 14362673238) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 138002669273124) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434528969722038816768052) (lf 1098992668220751892) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161436819) (lf 13087653966) (lf 14161436819) (lf 14161436819)) (node (lf 1548459) (lf 116559910174798) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 1130534361642156102) (lf 6510321693) (lf 6510321693)) (node (lf 136905641238713) (lf 1153030367264423972) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269899) (lf 1135019269370642508) (lf 1269899) (lf 1269899)) (node (lf 7822338331541218279556) (lf 139654620758136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 8707601867903835865096) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 1153030369411907652) (lf 3326217) (lf 3326217))) (node (node (lf 8486285992611741450374) (lf 136349911810076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124496039062568972) (lf 1098963530625744908) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1117020815994978472) (lf 666610816082149390) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3457357))))) (node (node (node (node (node (lf 155653) (lf 3440975) (lf 155653) (lf 155653)) (node (lf 128104447402149) (lf 9298077833243826683932) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082829) (lf 698140415144149006) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 936839991487938574) (lf 15906726059) (lf 15906726059))) (node (node (lf 1188989884648439812) (lf 13086867491) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101716973740197) (lf 954873083440300104) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 1062939682415673380) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 1098959680724205588) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46732801122323) (lf 900818892459933748) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564827) (lf 112162266251316) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 13959913560) (lf 6241755165) (lf 6241755165)) (node (lf 1040507) (lf 1098992669294493732) (lf 1040507) (lf 1040507))) (node (node (lf 10478164998020038606860) (lf 117653516173379) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 47834058006599) (lf 9150539935839179931724) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 7305739390291907379208) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 1098992671441977412) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 109961766567966) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132620) (lf 1071941932995690510) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 114358739468302) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7453250302387237781643) (lf 13087522846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 98967589863476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430036119) (lf 1130537658029604902) (lf 14430036119) (lf 14430036119)) (node (lf 9150688575524852891828) (lf 828744800714293270) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 99516339626117) (lf 13690830915) (lf 99516339626117) (lf 99516339626117)) (node (lf 12684992669) (lf 12214452278) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 130852286480472) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345131196) (lf 8560172046994641551398) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140077751713934) (lf 1008923970718318659) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259987013) (lf 1130493675550572552) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 1062963870396416008) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 1098992671576195142) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 9372062969021915398174) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123159329734856) (lf 85222083985428) (lf 123159329734856) (lf 123159329734856)) (node (lf 131407344877742) (lf 936831195797438484) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7527046286980775231620) (lf 1597608) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282290327) (lf 17047060606) (lf 12282290327) (lf 12282290327)) (node (lf 12691900407449987481672) (lf 114362363895876) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 17114652855) (lf 1071939182068957206) (lf 17114652855) (lf 17114652855))) (node (node (lf 10671546503) (lf 16644595832) (lf 10671546503) (lf 10671546503)) (node (lf 581699) (lf 139651399532616) (lf 581699) (lf 581699)) (node (lf 1585320401457348696) (lf 1130537662727225452) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304359002337) (lf 1153055656166457382) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1315106070263537698) (lf 94569275555868) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 114912455614601) (lf 1130533257969762312) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 936830095748923404) (lf 6912794663) (lf 6912794663)) (node (lf 3424565) (lf 130855843250264) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3424633) (lf 4764852231) (lf 4764852231)) (node (lf 12282405043) (lf 900818892795478068) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 1062934734277804054) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 8560117993903508357140) (lf 16309182643) (lf 16309182643))) (node (node (lf 1006739465) (lf 112163273670732) (lf 1006739465) (lf 1006739465)) (node (lf 16711622837) (lf 14228504660) (lf 16711622837) (lf 16711622837)) (node (lf 1826971) (lf 140750642700356) (lf 1826971) (lf 1826971)) (node (lf 1693419988130136120) (lf 8560118002699601379364) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 12416376969) (lf 1144024264971190339) (lf 12416376969) (lf 12416376969)) (node (lf 97926681115943859833552900) (lf 136353669906516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827427) (lf 936826796945555464) (lf 827427) (lf 827427)) (node (lf 3326211) (lf 1044936275599753272) (lf 3326211) (lf 3326211))) (node (node (lf 1324087979878400006) (lf 98966515908636) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 15772262603) (lf 1130511268005314572) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915945) (lf 1062963870664851468) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342661) (lf 140753461166168) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168319113) (lf 9371900838335818137628) (lf 101716168319113) (lf 101716168319113)) (node (lf 121510062301381) (lf 1130494775464869902) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 936849887092736014) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490004101) (lf 10469531676) (lf 13490004101) (lf 13490004101)) (node (lf 134702322573461) (lf 1117004869049188428) (lf 134702322573461) (lf 134702322573461)) (node (lf 52232775721031) (lf 140754334023716) (lf 52232775721031) (lf 52232775721031)) (node (lf 139104933028053) (lf 1153055654958497812) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10182981046450943836164) (lf 1008913530995081268) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2056371) (lf 123157382692916) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 129756331991148) (lf 16980386013) (lf 16980386013)) (node (lf 2056435) (lf 140748494929956) (lf 2056435) (lf 2056435))) (node (node (lf 121506572181645) (lf 138546787237955) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 1117009263874179150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 936856483759947784) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 1071964470836396100) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 117658348077086) (lf 15772016811) (lf 15772016811)) (node (lf 61028197523471) (lf 698140415546802196) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413930401964) (lf 1098992667818098702) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5167620109) (lf 107212987547678) (lf 5167620109) (lf 5167620109)) (node (lf 31339772698647) (lf 1144013272942362676) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 1130512370469748792) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712098007) (lf 8560172038198548529174) (lf 16712098007) (lf 16712098007))) (node (node (lf 7822230220957683957892) (lf 639043) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309023) (lf 136351656640566) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 17180876888) (lf 6376054815) (lf 6376054815)) (node (lf 2089087) (lf 891803991590617126) (lf 2089087) (lf 2089087))) (node (node (lf 1843357) (lf 1117015865977405536) (lf 1843357) (lf 1843357)) (node (lf 57729259986953) (lf 1130504670667014152) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 1044909887320686600) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 1071965570348023878) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971407) (lf 109962706878536) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309199059) (lf 1130533258775068692) (lf 16309199059) (lf 16309199059)) (node (lf 7449976937) (lf 1153003977911222292) (lf 7449976937) (lf 7449976937))) (node (node (lf 5301723147) (lf 116559507521571) (lf 5301723147) (lf 5301723147)) (node (lf 171527639580724) (lf 1117004869317623884) (lf 171527639580724) (lf 171527639580724)) (node (lf 778323) (lf 107762542116932) (lf 778323) (lf 778323)) (node (lf 1144050661036179638) (lf 9003056025554968707094) (lf 1144050661036179638) (lf 1144050661036179638))) (node (node (lf 14429642887) (lf 17046683683) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 123158993305676) (lf 1630403) (lf 1630403)) (node (lf 193520556818520) (lf 140753461534830) (lf 193520556818520) (lf 193520556818520)) (node (lf 141304291885304) (lf 1153029269094957112) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 99517413531813) (lf 819749700650844188) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595131529) (lf 1130537656016338952) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1153011673955860492) (lf 15638257831) (lf 15638257831)) (node (lf 3211577) (lf 1071984268622545000) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 12215189558) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 140754333909014) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867093) (lf 936857584076898324) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 149534520999944) (lf 138550008840259) (lf 149534520999944) (lf 149534520999944)) (node (lf 499763) (lf 16912859260) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 108862053744710) (lf 2056395) (lf 2056395)) (node (lf 16712114409) (lf 8707745998485074772004) (lf 16712114409) (lf 16712114409))) (node (node (lf 1515657) (lf 954875284275494988) (lf 1515657) (lf 1515657)) (node (lf 125908377215173) (lf 136353804124246) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 1152999579059339272) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 1153051259327840312) (lf 3482023) (lf 3482023))) (node (node (lf 100617059377319) (lf 8264961085922410414108) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679437) (lf 85221547114508) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 1098955282677694476) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293511) (lf 1153055660864077932) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 1335429) (lf 1335429)) (node (lf 828755251310133384) (lf 11275583518) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121510062301325) (lf 891797947900542990) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501029) (lf 936856484162600974) (lf 8389501029) (lf 8389501029))) (node (node (lf 1006739467) (lf 107212853329948) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 1135023665605214292) (lf 134702591025301) (lf 134702591025301)) (node (lf 12617996333166656897046) (lf 1130512369261789222) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 136905641074869) (lf 8560027923010472411158) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14295408787) (lf 900827140072210486) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150015983770) (lf 7896107282434980642868) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 138005085552756) (lf 14832803997) (lf 14832803997)) (node (lf 14020088513050675216444) (lf 1153052357497307172) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551960965571011592206) (lf 963886881576763476) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 118210990497927) (lf 16845045787) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 936857583271591944) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 9003074065242245660740) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 139648580960286) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920488879339945998) (lf 1130494775867523092) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449927759) (lf 8781695092272004923406) (lf 7449927759) (lf 7449927759))) (node (node (lf 95118293049477) (lf 1116979577060089886) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416639155) (lf 13423181896) (lf 12416639155) (lf 12416639155)) (node (lf 53332287332425) (lf 1130531062167699512) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114800311) (lf 8560181045397803286550) (lf 17114800311) (lf 17114800311))) (node (node (lf 47830836371463) (lf 14228676692) (lf 47830836371463) (lf 47830836371463)) (node (lf 12819292319) (lf 9150503894947532996662) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 1071984265065775208) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544365527102) (lf 114360350081062) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 352291) (lf 1144037459110920259) (lf 352291) (lf 352291)) (node (lf 57730333745161) (lf 1130512367248523272) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369543845) (lf 1153049057083326472) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 9003056051943247773766) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 855780147877691534) (lf 1425576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309182611) (lf 1130494776001740822) (lf 16309182611) (lf 16309182611)) (node (lf 202317522370664) (lf 8560027921910960783380) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 96217938911371) (lf 11678351523) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107974313) (lf 139649520484430) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827037) (lf 1130531062973005892) (lf 1827037) (lf 1827037)) (node (lf 1144047361695858870) (lf 1153055655092715542) (lf 1144047361695858870) (lf 1144047361695858870))) (node (node (lf 100615985488007) (lf 918844288233209928) (lf 100615985488007) (lf 100615985488007)) (node (lf 46734412161093) (lf 14227767374) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821471) (lf 7231754255613330292744) (lf 17248821471) (lf 17248821471)) (node (lf 141304157634784) (lf 8707755016679445807160) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 125906229469349) (lf 963864888726962204) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044945627757707400) (lf 698139315498287116) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1892551) (lf 936856484028383244) (lf 1892551) (lf 1892551)) (node (lf 3359035) (lf 1099008065410072684) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134610055) (lf 3473789) (lf 10134610055) (lf 10134610055)) (node (lf 64324987412501) (lf 13691584588) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470319253) (lf 891802896575283236) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329169461) (lf 1153030366190682132) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 1425475) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558540946620442) (lf 963880283097710664) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 1062958374113345606) (lf 6510321749) (lf 6510321749)) (node (lf 16712016057) (lf 8560181053094384680996) (lf 16712016057) (lf 16712016057))) (node (node (lf 1286299) (lf 1008918479804039244) (lf 1286299) (lf 1286299)) (node (lf 117111747289221) (lf 138553498501216) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 7305649318299359805448) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 891820484265033796) (lf 3211529) (lf 3211529))) (node (node (lf 100617059360903) (lf 116558702215196) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 1062934733606715404) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 1153055654421626892) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3211609) (lf 1335431) (lf 1335431)) (node (lf 1044936279962468488) (lf 98966650126366) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130305886822541) (lf 85221681332238) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 936857583674245134) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 1135014318951071772) (lf 13624254603) (lf 13624254603)) (node (lf 134702322458773) (lf 112161864384588) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 1130531060959739942) (lf 118211661586583) (lf 118211661586583)) (node (lf 134705544077493) (lf 747680007421476886) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14295474325) (lf 13422362659) (lf 14295474325) (lf 14295474325)) (node (lf 8389107741) (lf 9150539922645040398388) (lf 8389107741) (lf 8389107741)) (node (lf 9298167940976408625308) (lf 138004279394392) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224719037) (lf 8560118003799113007142) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10671546511) (lf 1117009268907638868) (lf 10671546511) (lf 10671546511)) (node (lf 8486466154191170060422) (lf 1130484879457419272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 9002902895471056437256) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 114362497564742) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 846771849111306380) (lf 9371864810638310735902) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123159329734856) (lf 891797948303196180) (lf 123159329734856) (lf 123159329734856)) (node (lf 140203773485231) (lf 1153055654555844622) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 774704907278172292) (lf 1144001175226966046) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12416639127) (lf 14362706006) (lf 12416639127) (lf 12416639127)) (node (lf 12691792317210438565960) (lf 1130537659237564472) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17114751191) (lf 114359276339222) (lf 17114751191) (lf 17114751191))) (node (node (lf 10256777044238822162438) (lf 15033172035) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17114325151) (lf 117661166649416) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 140754334580840) (lf 14967038111) (lf 14967038111)) (node (lf 141304358887647) (lf 1044926379995103270) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1400995) (lf 1144052856904466556) (lf 1400995) (lf 1400995)) (node (lf 114912455614661) (lf 137997836812296) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 7305550241306580729868) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 1153052359779008582) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3391859) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 138550143418492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 114359612391446) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662547) (lf 8560036929110215540756) (lf 16443662547) (lf 16443662547))) (node (node (lf 95667109314694) (lf 1409091) (lf 95667109314694) (lf 95667109314694)) (node (lf 136901614297257) (lf 12215238710) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810587) (lf 1130534361507938372) (lf 1810587) (lf 1810587)) (node (lf 66528305946681) (lf 8560036937906308562980) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10134659209) (lf 963880284506996808) (lf 10134659209) (lf 10134659209)) (node (lf 97926681115943860034904130) (lf 16912449614) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214564942032) (lf 1152998479547695112) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3219847) (lf 1044949475108126776) (lf 3219847) (lf 3219847))) (node (node (lf 8412490009117514285188) (lf 11678220316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302231115) (lf 747682759690207244) (lf 5302231115) (lf 5302231115)) (node (lf 8121032807) (lf 936857583540027404) (lf 8121032807) (lf 8121032807)) (node (lf 3178821) (lf 1062977062656868440) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 64324987297813) (lf 15033761888) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 90170356072484) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434676557187076642734132) (lf 140751448211476) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 7748434236364146507923) (lf 139651064381566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548443) (lf 136351119769678) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 1098987171132375110) (lf 6241820749) (lf 6241820749)) (node (lf 141303956185273) (lf 114360215863332) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1286173) (lf 1144026463994478659) (lf 1286173) (lf 1286173)) (node (lf 8412634141899923931268) (lf 139654889193596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 1153011673687425032) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 114362363347012) (lf 3375377) (lf 3375377))) (node (node (lf 8486322021408760414342) (lf 138548935098396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124504285601153036) (lf 1130537656284774412) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449976939) (lf 8559955861018387841038) (lf 7449976939) (lf 7449976939)) (lf 3490125))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 101716168335497) (lf 9371864809538799108124) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886871749) (lf 1130485979371716622) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 747675609374965774) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342520455) (lf 878288799225069596) (lf 11342520455) (lf 11342520455)) (node (lf 134702591025331) (lf 963880282695057480) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269653250196) (lf 1071946881670430756) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664576181) (lf 140747421188116) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29139004465157) (lf 900827139937992756) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056383) (lf 12080234548) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 16846028888) (lf 8389369885) (lf 8389369885)) (node (lf 1007731) (lf 140751448342564) (lf 1007731) (lf 1007731))) (node (node (lf 10537312397) (lf 117660831105102) (lf 10537312397) (lf 10537312397)) (node (lf 56630687948871) (lf 9298113888429124780108) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990819) (lf 936849886690082824) (lf 1990819) (lf 1990819)) (node (lf 3195157) (lf 140751448604740) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 112160789856286) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 1130534357884059662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598604) (lf 1044949472289554446) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1155085) (lf 900827138461597726) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 954862088592457780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917328870719638) (lf 140748629696550) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298262528114529304756) (lf 8560117995003019984918) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117108525670533) (lf 13691805772) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091053) (lf 116560447045686) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 138004682096728) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513900345000124) (lf 8707745999584586399782) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302685) (lf 1008923977362178134) (lf 1302685) (lf 1302685)) (node (lf 40136939708425) (lf 747682759421771784) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 1071971069651173384) (lf 15638241477) (lf 15638241477)) (node (lf 3473695) (lf 140751448621126) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763625100) (lf 11678351528) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 137998642118676) (lf 1728595) (lf 1728595)) (node (lf 139654017663150) (lf 675621313871790100) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 918828892453707908) (lf 109962438402120) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7010591510958326464662) (lf 918844286689706056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 114362363633732) (lf 778333) (lf 778333)) (node (lf 17114521783) (lf 1098960780235833366) (lf 17114521783) (lf 17114521783))) (node (node (lf 12282224791) (lf 16912769148) (lf 12282224791) (lf 12282224791)) (node (lf 614467) (lf 13690847308) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 140754334613612) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358969569) (lf 7305793459875714990136) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1315106069256880132) (lf 95668787183644) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128106595147913) (lf 1071941932593037320) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 936831195260567564) (lf 16040927463) (lf 16040927463)) (node (lf 3408183) (lf 134154378182744) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (node (lf 12148170899) (lf 954862088324022324) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 1130534358420930582) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1153022669609173012) (lf 2007157) (lf 2007157))) (node (node (lf 122893) (lf 13087637582) (lf 122893) (lf 122893)) (node (lf 16711622825) (lf 14362722390) (lf 16711622825) (lf 16711622825)) (node (lf 1728715) (lf 140754334285892) (lf 1728715) (lf 1728715)) (node (lf 1693419987324829752) (lf 1153022670682914852) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 1220745) (lf 1144024269602144328) (lf 1220745) (lf 1220745)) (node (lf 117111747322053) (lf 138552693194836) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 639585919782993928) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 1071957873766629432) (lf 3350935) (lf 3350935))) (node (node (lf 1324114369164140578) (lf 100066027552796) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 13758980235) (lf 891797947766325260) (lf 13758980235) (lf 13758980235)) (node (lf 128108608430249) (lf 1098992667683880972) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162439) (lf 140753863868504) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 128105521160357) (lf 9372080982320913285148) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306155323589) (lf 828747553117241358) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 828740402667782158) (lf 1941613) (lf 1941613))) (node (node (lf 13490266249) (lf 13087506460) (lf 13490266249) (lf 13490266249)) (node (lf 103916265447589) (lf 117659019165774) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 1130504672680280102) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028021) (lf 7305649325995941199894) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10182981059645083369476) (lf 12214362166) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1400987) (lf 136351522422836) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 138004548681836) (lf 15101304989) (lf 15101304989)) (node (lf 2056427) (lf 8707908128071660404772) (lf 2056427) (lf 2056427))) (node (node (lf 8117414155484147122316) (lf 138551552344142) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821732469624815622) (lf 9298122900026426048596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 882780299661443080) (lf 7315726437) (lf 7315726437)) (node (lf 3277079) (lf 140750642413636) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 15771984011) (lf 123155906297886) (lf 15771984011) (lf 15771984011)) (node (lf 12322920488879339946054) (lf 1130485979774369812) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9298226494919463764140) (lf 140751448162318) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95118293049483) (lf 954849988058832926) (lf 95118293049483) (lf 95118293049483)) (node (lf 93694038668630720082395158) (lf 12215222326) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348809) (lf 114361558589496) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712097975) (lf 8707745990788493377558) (lf 16712097975) (lf 16712097975))) (node (node (lf 1237015) (lf 1597518) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 138550679928886) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 17181925464) (lf 8523604047) (lf 8523604047)) (node (lf 1720444884832075870) (lf 8560181054193896308774) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 15033680028) (lf 1135030262339436640) (lf 15033680028) (lf 15033680028)) (node (lf 57730333745221) (lf 882790748243132424) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 140746615881736) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 1098987168514900038) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 131404458746023) (lf 112161730134092) (lf 131404458746023) (lf 131404458746023)) (node (lf 14295916691) (lf 1130537656821645332) (lf 14295916691) (lf 14295916691)) (node (lf 909421) (lf 7305649324896429572116) (lf 909421) (lf 909421))) (node (node (lf 2080497671) (lf 116561320149076) (lf 2080497671) (lf 2080497671)) (node (lf 1405189058262908980) (lf 1135019267827138636) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 778315) (lf 107760394633284) (lf 778315) (lf 778315)) (node (lf 1144050661036048566) (lf 1153049058022850582) (lf 1144050661036048566) (lf 1144050661036048566))) (node (node (lf 14429905047) (lf 17046986878) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 136353133035596) (lf 1663171) (lf 1663171)) (node (lf 193520556802136) (lf 140754334629998) (lf 193520556802136) (lf 193520556802136)) (node (lf 1157564759124410592) (lf 936857586492817464) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 95119098552453) (lf 11544002588) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035209) (lf 140747891343368) (lf 128107132035209) (lf 128107132035209)) (node (lf 1958119) (lf 1153012773467504652) (lf 1958119) (lf 1958119)) (node (lf 3277113) (lf 1099005866386817128) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 16308920467) (lf 900819992307105846) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726246480931749908) (lf 1130504672546062372) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727597867061) (lf 891794095985967124) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 138551552737404) (lf 1204243) (lf 1204243)) (node (lf 499739) (lf 17047076990) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 138001997561926) (lf 1663131) (lf 1663131)) (node (lf 16712114361) (lf 1153029267752779812) (lf 16712114361) (lf 16712114361))) (node (node (lf 101165137297544) (lf 963882483530252364) (lf 101165137297544) (lf 101165137297544)) (node (lf 117111478853765) (lf 138552827412566) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 8559955857719852957704) (lf 1925349) (lf 1925349)) (node (lf 3514795) (lf 1153052358839484472) (lf 3514795) (lf 3514795))) (node (node (lf 96218610196615) (lf 109961632350236) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551710789) (lf 137998105247756) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835670185) (lf 140746884317196) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342663) (lf 1153055660998295662) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 1044936279962468516) (lf 11544018974) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130306155323533) (lf 1130512367651176462) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 882783598196326414) (lf 8389501005) (lf 8389501005))) (node (node (lf 5033271307) (lf 954870333855924252) (lf 5033271307) (lf 5033271307)) (node (lf 103915996881045) (lf 1144030864859971668) (lf 103915996881045) (lf 103915996881045)) (node (lf 12617996333166656798742) (lf 114360350629926) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 139104664461525) (lf 1153011674626949142) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99516339626131) (lf 954863182198366262) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548349) (lf 954862082686828596) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 17181573275) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050138345532) (lf 1153055656032239652) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10551960982613777399830) (lf 1008922871206674499) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1035945575462789314) (lf 698134917183275016) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852630117) (lf 891787498916200456) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 1153051260133146692) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 103915460010125) (lf 7822338308443889827870) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879339913230) (lf 1130504671472320532) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8523735119) (lf 1153049057485979662) (lf 8523735119) (lf 8523735119))) (node (node (lf 112710479093893) (lf 1116999920575774750) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819308727) (lf 13691617356) (lf 12819308727) (lf 12819308727)) (node (lf 66526963769429) (lf 1062950677531951160) (lf 66526963769429) (lf 66526963769429)) (node (lf 16711999703) (lf 8707754997987748134934) (lf 16711999703) (lf 16711999703))) (node (node (lf 47832447049751) (lf 14362001475) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325175) (lf 112163608428616) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 1130534363923857512) (lf 17114603743) (lf 17114603743)) (node (lf 17249067247) (lf 1044949473900167206) (lf 17249067247) (lf 17249067247))) (node (node (lf 417827) (lf 1135043453861691459) (lf 417827) (lf 417827)) (node (lf 12101532535098123534404) (lf 114359612276744) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9003074085041038983332) (lf 1153051256106614792) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162407) (lf 1153049061244076102) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 109962841096264) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929188018558074372242) (lf 1130504671606538262) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 7305658332095684329492) (lf 1990771) (lf 1990771))) (node (node (lf 96217938911367) (lf 13087654060) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416639157) (lf 1135023665873649748) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 1062957274601717828) (lf 1810643) (lf 1810643)) (node (lf 2039929) (lf 7305658340891777351716) (lf 2039929) (lf 2039929))) (node (node (lf 118209782210711) (lf 109964249645128) (lf 118209782210711) (lf 118209782210711)) (node (lf 42336097181701) (lf 14362001486) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101305041) (lf 7305541231908302716936) (lf 15101305041) (lf 15101305041)) (node (lf 3162371) (lf 9002902921859335503928) (lf 3162371) (lf 3162371))) (node (node (lf 125905424130181) (lf 1116987276057837596) (lf 125905424130181) (lf 125905424130181)) (node (lf 1044949476249747592) (lf 1130484879725854732) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1892519) (lf 882782498684698636) (lf 1892519) (lf 1892519)) (node (lf 3391803) (lf 140753327751276) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 1376334) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 1130512369127571492) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676557187077582389300) (lf 114359142121492) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161191059) (lf 1597614) (lf 14161191059) (lf 14161191059)) (node (lf 1564861) (lf 1144024268192858184) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 1130533262130511942) (lf 6510321741) (lf 6510321741)) (node (lf 141303956283625) (lf 8707755005684329529380) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1302683) (lf 1117004870861127756) (lf 1302683) (lf 1302683)) (node (lf 125908377182341) (lf 139653010145376) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 936838891573641224) (lf 1925351) (lf 1925351)) (node (lf 3260681) (lf 8560181070686570725444) (lf 3260681) (lf 3260681))) (node (node (lf 127005875364007) (lf 117658213859356) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124504285601153092) (lf 1071941932861472780) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9150634525732254580904) (lf 7305577264003856629774) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375437)))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 1597575) (lf 1597575)) (node (lf 1044936279962452104) (lf 9150395795362336374814) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8707854109071898132676) (lf 1044920335231418382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 891790797451083790) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476787339) (lf 1144021518205829148) (lf 11476787339) (lf 11476787339)) (node (lf 6936804533563976614036) (lf 12081004596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134423) (lf 1062940781927301158) (lf 14430134423) (lf 14430134423)) (node (lf 9298276040563618513108) (lf 1153012774138593302) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12147925125) (lf 13423108168) (lf 12147925125) (lf 12147925125)) (node (lf 12685058221) (lf 9372062981116543303732) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 129749620555803) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 1153022670817132582) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12819095695) (lf 1135023662652096579) (lf 12819095695) (lf 12819095695)) (node (lf 1035945575395639430) (lf 698140414741495816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 1153030365385375752) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 1044949476047650886) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674276) (lf 1144001175227056158) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027423944) (lf 1130512368053829652) (lf 14027423944) (lf 14027423944)) (node (lf 140203773452463) (lf 6051207677487115059220) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 918820095354028164) (lf 11544101027) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12282388647) (lf 15033794656) (lf 12282388647) (lf 12282388647)) (node (lf 12691900407449987498068) (lf 140754334187576) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 17114751159) (lf 1044949472826425366) (lf 17114751159) (lf 17114751159))) (node (node (lf 10671546515) (lf 15033983072) (lf 10671546515) (lf 10671546515)) (node (lf 1144019320927797406) (lf 123158724870216) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17114587295) (lf 1071986464089030764) (lf 17114587295) (lf 17114587295)) (node (lf 17114718431) (lf 140748629147686) (lf 17114718431) (lf 17114718431))) (node (node (lf 1466531) (lf 86871887822876) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 1044920334828765192) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 936826797213990924) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 1153055658313941062) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3195253) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 139649655046270) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 138002669158422) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 7305739396888977145876) (lf 16443662515) (lf 16443662515))) (node (node (lf 95668115988618) (lf 1597612) (lf 95668115988618) (lf 95668115988618)) (node (lf 16711622839) (lf 13423198280) (lf 16711622839) (lf 16711622839)) (node (lf 1827027) (lf 1130537660042870852) (lf 1827027) (lf 1827027)) (node (lf 66527500640313) (lf 1153012775078117412) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416376981) (lf 1008916280780783688) (lf 12416376981) (lf 12416376981)) (node (lf 97926090784102505085681668) (lf 17046683726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 6051171642093026263048) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 1062963873617641528) (lf 3260675) (lf 3260675))) (node (node (lf 8412526037914533249156) (lf 918829991964803100) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7181279307) (lf 1130494775330652172) (lf 7181279307) (lf 7181279307)) (node (lf 8121032777) (lf 1153030365653811212) (lf 8121032777) (lf 8121032777)) (node (lf 3195205) (lf 1071984262045827160) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 93089501971846011145191444) (lf 16644374648) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990909030104334484) (lf 137999715860516) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104933028083) (lf 1044916484390453268) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 12080021539) (lf 1220629) (lf 1220629)) (node (lf 2056381) (lf 1144050656471924856) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 1130537660177088582) (lf 8389369941) (lf 8389369941)) (node (lf 1153058410180968632) (lf 1044949473765949476) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10478020865789331144716) (lf 1144026468625399884) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8412670170696942895236) (lf 9150539933640156676168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 936839991085285384) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 1044949475913433156) (lf 3408145) (lf 3408145))) (node (node (lf 8486322024707295297670) (lf 139648446742556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124504285601103884) (lf 140747891376140) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7315742795) (lf 936831195394785294) (lf 7315742795) (lf 7315742795)) (lf 3539277))))) (node (node (node (node (node (lf 548871) (lf 3490127) (lf 548871) (lf 548871)) (node (lf 128105521160359) (lf 1008892084881047580) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713566560397) (lf 738675560569667598) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 8560036925811680657422) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490004103) (lf 107213927710748) (lf 13490004103) (lf 13490004103)) (node (lf 99517816152213) (lf 1117002670025932872) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1130534359360454692) (lf 1761367) (lf 1761367)) (node (lf 134706483601589) (lf 9003056024455457079316) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46732801187861) (lf 107214463942708) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466539) (lf 116560312827956) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 127557308735592) (lf 15101305045) (lf 15101305045)) (node (lf 2072827) (lf 1044925280483475492) (lf 2072827) (lf 2072827))) (node (node (lf 14832345229) (lf 123158389325902) (lf 14832345229) (lf 14832345229)) (node (lf 47834057990151) (lf 9371900864724097204300) (lf 47834057990151) (lf 47834057990151)) (node (lf 1597603) (lf 1153022668803866632) (lf 1597603) (lf 1597603)) (node (lf 3277077) (lf 1044942872669519940) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 10603839518) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 140747891392526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598572) (lf 1062963870799069198) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1946263563) (lf 918841536971112478) (lf 1946263563) (lf 1946263563)) (node (lf 9002857885867424645268) (lf 1008905284121002036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 140754334040102) (lf 53332287348821) (lf 53332287348821)) (node (lf 9298276040562678857908) (lf 1153022669743390742) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 117110136348821) (lf 639011) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091037) (lf 117659958689846) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 138005084799064) (lf 6376054863) (lf 6376054863)) (node (lf 9445872513899808129212) (lf 1153029267886997542) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15100797085) (lf 1117010363385823299) (lf 15100797085) (lf 15100797085)) (node (lf 57730333745223) (lf 1130494775062216712) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241445) (lf 1098992667415445512) (lf 15638241445) (lf 15638241445)) (node (lf 3490079) (lf 1044943972181147718) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 96218744414351) (lf 98967590600756) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 1130531059751780372) (lf 5839167571) (lf 5839167571)) (node (lf 139654017630382) (lf 8559964871516177481748) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1171471) (lf 109964250382408) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 954873083708735560) (lf 1515577) (lf 1515577)) (node (lf 761939) (lf 138002669535300) (lf 761939) (lf 761939)) (node (lf 15503909047) (lf 140747555405846) (lf 15503909047) (lf 15503909047))) (node (node (lf 14429708439) (lf 16912449603) (lf 14429708439) (lf 14429708439)) (node (lf 680003) (lf 116561923440716) (lf 680003) (lf 680003)) (node (lf 1585320401457348696) (lf 1099009161364930670) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304224751841) (lf 936856486981173304) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 10773348927598900822020) (lf 11275567132) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107132035269) (lf 1130534357481406472) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908967) (lf 1153003977374351372) (lf 1908967) (lf 1908967)) (node (lf 3424567) (lf 17181573208) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (node (lf 16308936883) (lf 1116991674909655092) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 1130537656955863062) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329415253) (lf 936856484565254164) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 122889) (lf 116559776604244) (lf 122889) (lf 122889)) (node (lf 1116994424628740264) (lf 15033811040) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 2056403) (lf 114362498113606) (lf 2056403) (lf 2056403)) (node (lf 13872496542763149099064) (lf 936856485638996004) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1515669) (lf 112163272900684) (lf 1515669) (lf 1515669)) (node (lf 125907840344261) (lf 139652204838996) (lf 125907840344261) (lf 125907840344261)) (node (lf 843811) (lf 8559928836122088685576) (lf 843811) (lf 843811)) (node (lf 3416479) (lf 140749837107256) (lf 3416479) (lf 3416479))) (node (node (lf 1324114368157466630) (lf 7527091322972686172188) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 15772246155) (lf 1130512367516958732) (lf 15772246155) (lf 15772246155)) (node (lf 136904835899593) (lf 140751448145932) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211591) (lf 1153052362060709992) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 128104447385737) (lf 810740302507048990) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724033677) (lf 882790748645785614) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501035) (lf 1153022669206519822) (lf 8389501035) (lf 8389501035))) (node (node (lf 900812293645844612) (lf 900827138327379996) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101716973625493) (lf 963886879764824148) (lf 101716973625493) (lf 101716973625493)) (node (lf 47834326425623) (lf 1130511269750145062) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641205973) (lf 936838892513165334) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10537312403) (lf 13087719478) (lf 10537312403) (lf 10537312403)) (node (lf 2056363) (lf 138550545711156) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 130855843618926) (lf 14832804045) (lf 14832804045)) (node (lf 2072701) (lf 9003056033251550101540) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 139651063988302) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 9372062998708729348180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852597349) (lf 8560172030501967134728) (lf 7852597349) (lf 7852597349)) (node (lf 3293463) (lf 9003056050843736145988) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 136350046027806) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322848423038629232654) (lf 738675560972320788) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1135037413527748780) (lf 1044913185855569934) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 112710479093899) (lf 963857187447791646) (lf 112710479093899) (lf 112710479093899)) (node (lf 11437260579666835947558) (lf 918834391085056054) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 66526963769431) (lf 138002669436984) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114800359) (lf 1153029266813255702) (lf 17114800359) (lf 17114800359))) (node (node (lf 47830836371475) (lf 14227767331) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523341855) (lf 139650191573046) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 1062977065811017832) (lf 6375989279) (lf 6375989279)) (node (lf 1720444884832075838) (lf 9002902911963730853926) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 303139) (lf 1135030259721961539) (lf 303139) (lf 303139)) (node (lf 48933166948361) (lf 1130511267736879112) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 8781695088973470040072) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 140750776631366) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 116559776645204) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 140754333892628) (lf 16309215443) (lf 16309215443)) (node (lf 909417) (lf 936838892378947604) (lf 909417) (lf 909417))) (node (node (lf 5301854223) (lf 117660831776854) (lf 5301854223) (lf 5301854223)) (node (lf 171531867463734) (lf 1144026467081896012) (lf 171531867463734) (lf 171531867463734)) (node (lf 680011) (lf 138001863344196) (lf 680011) (lf 680011)) (node (lf 1117025763931635894) (lf 1153051257046138902) (lf 1117025763931635894) (lf 1117025763931635894))) (node (node (lf 100615985488019) (lf 17046683715) (lf 100615985488019) (lf 100615985488019)) (node (lf 1728707) (lf 138552156323916) (lf 1728707) (lf 1728707)) (node (lf 141302345490641) (lf 140753864188020) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304291885280) (lf 891813887195267128) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 125905692598437) (lf 918828892453175324) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044949476249747652) (lf 140754333794312) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911047) (lf 936849886958518284) (lf 16040911047) (lf 16040911047)) (node (lf 3309881) (lf 140753059315816) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 100066833055798) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470319301) (lf 882795697320525860) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528305913909) (lf 8560181044298291658772) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1543675923) (lf 139649520484419) (lf 1543675923) (lf 1543675923)) (node (lf 1007677) (lf 109962840358984) (lf 1007677) (lf 1007677)) (node (lf 9224371956932425629850) (lf 1044943975603830854) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249018089) (lf 936857585150640164) (lf 17249018089) (lf 17249018089))) (node (node (lf 237595) (lf 1008918477656555596) (lf 237595) (lf 237595)) (node (lf 125907571875973) (lf 139652339056726) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990885) (lf 1153002877594271752) (lf 1990885) (lf 1990885)) (node (lf 3383707) (lf 1153055657374416952) (lf 3383707) (lf 3383707))) (node (node (lf 127005338443943) (lf 112160655638556) (lf 127005338443943) (lf 127005338443943)) (node (lf 42336231399437) (lf 1044920335097200652) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020816129425608) (lf 1153049057351761932) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424585)))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 1044928033423917192) (lf 11678236702) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306960629957) (lf 114359612325902) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 8560172033800502018062) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9597722763) (lf 1008892084880957468) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460773) (lf 1135043456814514296) (lf 134702859460773) (lf 134702859460773)) (node (lf 12617996332616565440534) (lf 138002669289510) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664461493) (lf 7305658333195195957270) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136283283) (lf 1135007169977540662) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074909) (lf 1116991671688085556) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 17181925584) (lf 14832738461) (lf 14832738461)) (node (lf 141304224719085) (lf 7305739406784581795878) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10551960982613777399822) (lf 1008922877850550356) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 963880284776317062) (lf 698136016694919176) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693637) (lf 8560181037701221892104) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 1153052359644790852) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 9150503881753393463326) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556937) (lf 882790749048438804) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438324303) (lf 9003083042754686468110) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552835717) (lf 1134993975838007326) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107859607) (lf 1409102) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 1130533261190987832) (lf 66526426865737) (lf 66526426865737)) (node (lf 16711999671) (lf 9002902903167637831702) (lf 16711999671) (lf 16711999671))) (node (node (lf 10256632915856606773254) (lf 14362894422) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819226783) (lf 13422411848) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 1130537662458789992) (lf 15101321375) (lf 15101321375)) (node (lf 17249067231) (lf 1062963872409681958) (lf 17249067231) (lf 17249067231))) (node (node (lf 1351843) (lf 1144050653250650179) (lf 1351843) (lf 1351843)) (node (lf 12101460469257547055112) (lf 138002669043720) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1892455) (lf 1153052355618258952) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 9003074066341757288518) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 1071952929991475342) (lf 112161864351820) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1744981) (lf 1130511268676403222) (lf 1744981) (lf 1744981)) (node (lf 13651140117478999998514) (lf 936839991890591764) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 783713206178758790) (lf 1409059) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 136901614297269) (lf 12081020980) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810635) (lf 1130533261996294212) (lf 1810635) (lf 1810635)) (node (lf 66528306077785) (lf 936839992964333604) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7896026205551422750854) (lf 954873085252239432) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 55531042086981) (lf 15033172046) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821469) (lf 936825697433911304) (lf 17248821469) (lf 17248821469)) (node (lf 3187075) (lf 1153030368606601272) (lf 3187075) (lf 3187075))) (node (node (lf 99517413499013) (lf 1135001674567352348) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044949476249731208) (lf 698140415009931276) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15503777959) (lf 8560172032700990390284) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 140753461969006) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 14228455508) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 114360216412196) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434676557187077582258228) (lf 1044949472692207636) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12013723795) (lf 109964250431560) (lf 12013723795) (lf 12013723795)) (node (lf 1548467) (lf 112161863614540) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 1071965573368102982) (lf 8389402717) (lf 8389402717)) (node (lf 141303956283577) (lf 9002902910864219226148) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269907) (lf 1135019264605519939) (lf 1269907) (lf 1269907)) (node (lf 8412670172896167502018) (lf 138555109113976) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 738665111585325064) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 8707755023276515573828) (lf 3293449) (lf 3293449))) (node (node (lf 8486322024707362447522) (lf 123155772080156) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12249052438445024641036) (lf 1130534357749841932) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1117020816129196200) (lf 936830095883141134) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3391821)))) (node (node (node (node (lf 1204363) (lf 3293529) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 100066161770526) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 1130531059349127182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 8560181040999756775438) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624270987) (lf 10940039198) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759972) (lf 900818893063913524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038151) (lf 1130533259983028262) (lf 14967038151) (lf 14967038151)) (node (lf 9298276040563618513076) (lf 7305739397988488773654) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14295408773) (lf 13422362691) (lf 14295408773) (lf 14295408773)) (node (lf 12685058205) (lf 109963377180726) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 129752774836312) (lf 6510338135) (lf 6510338135)) (node (lf 141304224653501) (lf 936856485773213734) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14966579343) (lf 1135023667417153620) (lf 14966579343) (lf 14966579343)) (node (lf 1646665) (lf 1130485978969063432) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 114358336815112) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 1062963874557165638) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 1062944631225090188) (lf 9371909846634584522782) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15034097868) (lf 114359612375060) (lf 15034097868) (lf 15034097868)) (node (lf 139654017663206) (lf 6124994653782087483412) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 918828891447050372) (lf 100066833752118) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388631) (lf 16644407416) (lf 12282388631) (lf 12282388631)) (node (lf 12691900403601495457864) (lf 891820488761327684) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16309215415) (lf 140751448227862) (lf 16309215415) (lf 16309215415))) (node (node (lf 12282159251) (lf 16644333688) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 136352864600136) (lf 1597507) (lf 1597507)) (node (lf 1144037465621446814) (lf 1130534364192292972) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445881521099197104318) (lf 9003056034351061729318) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351717) (lf 9150296715071022415900) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 1130531058946473992) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 639588118806249484) (lf 7449927751) (lf 7449927751)) (node (lf 3244331) (lf 127557308317784) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1543626759) (lf 3277173) (lf 1543626759) (lf 1543626759)) (node (lf 1466419) (lf 819754099502661684) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 137998776336406) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990867) (lf 936849887495389204) (lf 1990867) (lf 1990867))) (node (node (lf 95668115988614) (lf 109964250415176) (lf 95668115988614) (lf 95668115988614)) (node (lf 12416622761) (lf 13691633740) (lf 12416622761) (lf 12416622761)) (node (lf 1827019) (lf 140750642249755) (lf 1827019) (lf 1827019)) (node (lf 1693419988130267224) (lf 7305739405685070168100) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1237129) (lf 1135017065582231619) (lf 1237129) (lf 1237129)) (node (lf 97926681079912863791333380) (lf 117661971955796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 7231763262812585050120) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 1098992670636671032) (lf 3285391) (lf 3285391))) (node (node (lf 8412526040113556504708) (lf 954858788983832604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302214667) (lf 828747552983023628) (lf 5302214667) (lf 5302214667)) (node (lf 13282196222757368004680) (lf 114358605250572) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3260741) (lf 140753058463832) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93091568025198314593337380) (lf 16912810108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364884) (lf 1044925283906158628) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641320661) (lf 1062930883168370708) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 29139004465171) (lf 12080144436) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564851) (lf 100067638165556) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 140750777180230) (lf 6241820701) (lf 6241820701)) (node (lf 2056315) (lf 1062963872275464228) (lf 2056315) (lf 2056315))) (node (node (lf 10478164980977407000588) (lf 116553870327875) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670172895966150788) (lf 9372081006510169096264) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 747672310840082440) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 1062963874422947908) (lf 3457297) (lf 3457297))) (node (node (lf 101716168335525) (lf 7822338307344378200092) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912724082885) (lf 140754333827084) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 1153003977508569102) (lf 16040960235) (lf 16040960235)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p38301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x462c09d5001869240028c9c04723230614899518f805e00ac6e4518d86860e3409c918ba0c61fa28c4d16700ba212c8c3c083230b20b43bb51838ba601c41cd5181807e45228bfc5a30df217d287cc1af21f145f60d89174a2f706c40f35179836245de0f3911f010545d62de806503d145ce32c86ed0d9d45c61a58394a2df06c407782ab03d204ec8b6c7b920c7213c3c642a780ee0e62151c2a705ee0a8a353c07d20c51a8608d851308fd18be353856f0d4118ae317856d0c5545ae17e82f50e861cfa8b4c66d0cde2d928b3c5bb0bbd45963748f04a2c716cc0ef516188e213ba8afc0970175457632c869ea2b719642d7869e85670ad41598312a2b30ccc19b81fca2af0d242d981df022a049c01380af06fd455619882c48b0b16140135153a29a45548a98fbea2ab45347ad51538db63f328a8cfc31f7e192c7e0514f8fae21320e2c1af006a07128a6d14d1f8a1b647ac514d8dba1b5c7af514b9c4e19447125149812e02fa8a3c7090e0e1d32368c6590d451b3636685770da145160dc9092a28718d47e1514181b6089404b8242a27f0d24283850906fd44f630a8fd48f8f21943e3513b8b9a1cd43655139847a091411280bca26f1b2c36482c3094944d615d84a4a267025c05e513182f205cc05e485d90d22172897c09701b144b60dd8225004d44ae00d8588a253170c1c5c3430715449e1a18069071944963d7885f909e217a891c263062544860dc85d10b11447e3238770a23b0bec27747ad8f5a446e4348772a233191c42251178fca219c3b85115803242a2889ccbb04ea3132888c467221f21c4407c865101d4436022837ca2171624385865f09dd4426027837c90db17142f841c9835e415c0e4486390da1d9e3b388310a8d1da63b48862a20f13dc388510586820d7a881c8670fc944060d781c4a1ff094c32150fd8b8a17ba32dc70b0cb543ee32182230625196e32d84eea1f309d42c98039038d43de2c883ad0bbd43d616687b510ce1f22879c6990e4943c61ed84f507ed43be0a3853b0345031629e833b0e7d0306060800f018943b62878365083d1cb634a86830b110ff6381872c87f30fe426483fca1d71c1c288868b0e5143a624990e7a0b21e8a393c5150e4d439638387250e4e19642d48588a1c706dc02185b10522082c0ee50e1809e0de286fc01f003214ec06c475b8ee61d66005875b0eb1437630283e8a1af01ec86b50db8a921ccc86cc879105d435e1a584a30ba60e7286ac5a506ed434e2d382030be543460dc82b7040e07ea867c59303894336237847509dd432e2a081aca193154422050c78b9607ea06bc09d048e035a854c01f01b1001e0038001215109ae1358312a18b143c211481da1621f2a3afc75f103a12fa84fc173213d15362a689d48f9b213c3e650c3869206dc0288026a183112427750bf877a42aa85ed0b90bbd42ee43487849847309461184eea17342c442350b78b6601441bd47e1905a1f8285ac5cf073942ce40d90b190d21eb2857c487097d42b61e090ab8b9242723d9c0f306251d963b287b2814705e405150a98b22177c8248360a14f2124852c84f1039428e04f80d8a14309e458d509f89de0bf40c6439786960e5a84ec34b0731426e2e785d704a942461a59090a1330a242d8865d0d4942260e680268f3f42243cf4fff885e1dac3d2476f8ede1e7a388c7010e2120167ff8804a12f129c50550958bfe18fa849c5d503f942462eb8398a11f17540fd508d837207f2845c1a9035626f2844c87b105d421e089811f004d42162be869ea107088c12c50818a1e11f23ffc52109f210bc3b787fea0ff174c83ec34b073941ee82d8548a0f30d2c83bc5d7073941d60dc85d703f941ce2848437083d41c63a2874116e541be43d87fe8f0f213c3c3506d8cb21a72835c509083d41a6285832120cf1c1c393506590d21f72831c5d703f54186417881590f6205282fc79510611dae3b588048edf1dbc82ec82f0a91416e7fb8830a0b31da440b50578fc220b43d850558a2a1092829c5ed07ad414625f904f8fba21a440d504d8f8621943cb504b8446406a824c7dd10d2211a823c17502f20362822c66d06321c4a821c5ff0c4d41061118254a07f171c2f7503d844618840e7823c8bf315ac36545f78bee15ac2fc503b8aee15f431f50398ad615b431f50378eda21d281ac0a52067183481450318b9a1b2a42ac76b10a940be381852d0c6a1cb280fc317203d40b6183825ca05706ec0de8312a053088c12050278f6a219c3ed502587ca13ba811c707064a188c39450038e02400a810c06b011e003c06c501f8e02141433687128f2b21bc3ca501d863a088c0e5901b082a08f280dc1cb20330c7411d47c190de1f0280bc34d069e13ba80ac4ab088e11aa809c4470925404605b81d70485403e07e866508fd403603d8398a017098c804c223063a0c4a803c16f0a0a0602802c2610561400e2828712a00316bc1be483d8f56191e43387b48c8b19142ba864681bf033c7f840dd81ba005c06f47578eae20f42b44fff90ae21fa7fec3390e953fee224847e9ff3074410c4ff790de21b27fac06b01b13fc63818ff09fe721ec3cf4ff18a5e05c431a832f0e66065c7f7c8810f4f20e43d3487990f621e2565c0a504811e6e18e823c8edb1db43cd454d81562b2a2a5c5210a9113162a684c50a95) (ReplayFast.packedGroup 6 0x1e240478013008a01047738e4f23ba1b548e58efb1dae12342e581fb055247328eec789011e010472780451dce004c03383431df612348ee8ed70b8645ba8eec5cb03f617d4154858b07111e260338788a3b70d2c2e483c50731431e0dc86a6890b3b5c0dc90c68903120426a8484a3a7465c8e6c0ef08c204ec25f87918f221f5c41051cb9dc20aac2e1806706863bec246838d0fd2213c3c6813b01de465a8dfc34906f9469e8d7838ca33b15b4321518d8b8e17c2884c2ab1df612348e9838ca15f0c1c12947898686082476b81b10b860aac3c481e890d3057c74747dd85f2094a3c4c7bd0fae1fb41c6848d1df51e162b786c88b2b172c1048563879644221c4c03b08c203bc1b0813b0fb607f6433878881db3bf407681fd0712158c37c8f030b2a166c77f8ee723ca483a2b1c38901da07f48e685630aba1e1476b805b22ed1e162e4820723d63b9c2cb91db1dfd0e269078ee1071203b48e685c9069607f42b1855d0f0a3b5c02d80830eee20b43dd81e924261bac1cd8f03077a166c7734785871203b40fe858b0f0a473402c80830ef21f5c410877310d21f740dc86d50b921bac77d8f03239642bc2f686a68713483c1c48785a34e3a3a1c4c1fd01da3bec8e6805901061dcc3bb8869105a1f743c287bb21a20e2476b50d18ac615742b0c2ab03d10e260738e0101da47342e4834b03fa162c2b08c7918ee06e48df8ee70b2e166c77f8f030cb216241c48e4f08c203bc1ae810b021a0fac0bd82710182186434f438981ce380402381852322186c8af40eda37203b20f3c34900964772076ceef00ba07f42c5855d0102039c0748e011b92025c77d83891dc2079c76b81b90b96081c86880ed0be9079e02e855d03ce48121c4c1fd1dde039c70080e91b923bec04b805d0b16157404085c707123b5c0dc91fb03f617d416180ed87a23a3c1a4804b091a4674013818f01da4632909c2ab23a948463ee846110d2206c26141fda37207f2907c0e91b91483624386cca41703bc09d51cd8b920d2c8e6520983360362900c5790af6009a0f3c1b103ce1dda8e9d1c7235f46bc3f551bd80ba020a368c19b225d07f68de80e91b92463c0fe8eef1df6474c76b920100b6479477386d123ff1f7443491f98ee6020a8f2c34b0b42012c1de91dd88360dea8e9c1fd1dde3bec8de918f01d237240738e0118f231dc8df91ff1dcd07f68de918f03fa474a8c7c0e91b9200c40168ee71c9e0d7e20d919083fb171c0dc91e5037201741c080e91b92039c70091bd0b42171c0408c7918ee3bec04187730ef221a43eb87dd0fda0d7c8ee8ee703f607f48c791f8a40f106420384eea3cf16948f351bda40e3bbc1a585c7237a473601891cca3af126427751bda40e3bbc77d91bd1dae016c90091d70105480676b805b0102084c8f5808324023b9a903d1bd23a73b5c8e98efaa40b059c041802d1c9d474e1c491d31dc146a686f84ee87134814001838923523a3a1c4c5c300b60aac246813b231a1e344278388a3a7481401691d2a40b170c02d9178a407025c06d52018ee621a43ee835ea3ff0d7c3ee88690ee6020c02c90d71d1d0d7e018834101d237241af836107d611848c88e4ea37f16941de91f8a37b06e477f85c7237e07e407391bd1c01464602380e7232238028dfc0e701d238048df8dc8a3fb061402380bca3f3025c0dc834900960dec1be80270832101c22691f8a3f73bec02e83810b8e02048fd8ee707a200c42f780830b461dcc78188690fba468a8fdc097040e3b841c085c70b4a17bc8c780daa3f313bc8fbc19f01b146fe77f85c7037246fc04b81eb01b547d63548588a3e71c5c3a551f1857a0b0418951ef877a17ca41fc869107e15a28f6c1b903f547ae2e483bd221316942fa50af86960e6c85784572211476e2d091daa3d317fc31451e7877a17ba8f2cee1040e0ae40fd51e3868200c41b051e18bfe190a8efc5c50c8547762e583430b420b0c747848d071a16fc78085ff10da07ac32151db840e17c28d2d1a50c49476632c87170d39475e3b988690fba42ac1de8ee70da30d040188361234611843688f030526393a8eac4a31d1d474e0b38e4ea213117c2318ee72212393a8e8c7950f41473e1158312a39b3b9c1de8398a237446c3ee4189831204aa8e5c5c906961ae4375839b1e060ef477391c98062468a368c03106c2468c22b8f030b461b428e3c1b10b8607a28e2c5cb21a1470e3f581e7a35e079a8e0c24f1e0146fe0fe91bd849e193478051bb809e05b28dcc6ef1e0945f615586d904f243d48be51b78b7a0aac36e917d223246b28dac7e52367219c8d8c771010546be41687baa35b16342ef51ab8bbe0e2c8818844a35300b40ac8e4ea34b15f434e51a38682166c22f8360a31f07bc0f681eb07a20f542f68d75073e0ef477d91a31e023bbc2df805d068646941c687e510ce1dc40418003231e039c700919d031e066c8c68e8ea34b3bbc02e8487091a3a3c36786591e064694041918f234f039c700819b233946962df805d0ee61de443487d70f0a1fb41c5842b1c02066c0ab815901da393c231802d04f204328d1cd75049e46860738e00a33f1b2c31d8588a33b039c8ce43898686063c3f487750712020c067918f233b44bc700510d86960efc886519b80fa42428ccc6590b5e16228cbc1651c9d46562308360a317)) (q (ReplayFast.packedGroup 6 0xdf685d810c848b3a3c0fd80671dde0adc1df8ee71df60e7c076805f1c02175c1be8ee100de06e40468789238207e20fdc37d056e03b403781fb0d4e175c90c423f847e0be41224f01877e4272076c37d01d93b5e03281b1241645b48ba484d875a424a3dec5d3213903b615b8e8f1dae01940fd80ed0b7a3b84353839f22120d2c78082b68d4f3bec74781fb06960adc0768ee10dba1a9c76b81b10b7a0aac8ba87bd0fae208442690f70bbe3b9c2c583bf221a115c25f8f01890e460a353c6a7056e402c0fd4e4f80e24272353cee103f63bec15b808d077e3b9c78287891e021a9c77382b70dd2059424091cc8f1303b436e82b70b7241248cb46a781da3b8477d86dd1d1e07ec0dc86a705523b9c2c88f0506820adc0b28e4f0f120e2432c8487073945be01d9092a2cb01c4848c5cf2139402e03890909e0717fc31241e78b56079a427c33120151f963eb87bc83f70adc0b281fa8f1b0f94211439d8b9a0e720fdc1fb06fb05ac15b41fb9c9e03b477785bb1dc23bec0fd8ed722de45920fdceef01da3b8477d86dd074e393c2dd8343056e06e4037916f1d1e12341c687e50fd21754433884f10321e3425f920b08ae118c23082a91e063b9c0fd85af06920114046837ca2df057c15b51659d1e12348b75049807643dc8249092902f134440b8492a23344642ef508f83720b0c84747918f2204ea8b0c467216b20c4406c86f1019424e1a08591232941de01880829dff0d0c8b24dc98baa0ae48b94d75803e04aa07ac0f509dd31de23b916086c30d041b04a87836207a22b0c1b10b7a15823e7c32106251ed60d891c323a51dde2e691e0873b1cd4364439980f206e4161909286bf16a48ec42b79aea3bec1af839d0f6a03b424383991dde41dc76b82b70766481407685bd0eee20b43dd922123211ed66ba8efb06be03b42ec8217090e0e6477785d723210e766ba8efb06be121c1cc8eef01da1764770821d23aa121c1cc8eef01da0ecc02c839d1dae06c42de9213236e07a477f87b5231e46ca1cec059090e0e6477780ed076606e435382a9073a393c3e7808318ee00c477347cf855203b436e8777105a1f3c167439d80b247943ba920a873303b41d983430b7601741cc838c872b163c36b916686bf35d477d8a8706be372415b80ed076641dc76b839d072a1ed21cec0ed0b7a0d2c90f9221073941de0dc82b90d4d3726543834b01da17646e4821686bf2a1c0768d751df61764770917707ae46841af90b51d1d0d7e1a5835f1dae372603e907686bf03b41d991b71dfe03a41af8dc8a3432a1c0b690b580f60d2c076864f216a3c028bbcd75150e0d2c2e9839b00ee4682543c0ed1aea3bec1d98eef0b76017454391a91dae06c49118e4f005a45da911c05d01da16ec1a183b302ba0e647479165891a0e32543cd751dde03b477d85d907aa0ecc770821d0dba2a1c542848d1d1e0564727802d2312163c8b28f02a443175c8bd8ed6a43f03b403e921d1dad0ade02d82b703723b5a40bc81710ca209a15bc05b00b23b5c74782b70d4d48762de917aa42f01dc83e446988d21d9e3b3880ca35317548c8c0ed0ca2193c77f8f051e02453e2ff90798e6a18fa77ec60109dd31e603e907898ef013c1a481b918f231dc07380e91c02372403a80972322009c20c840701ea46a22b1d14f0ef10e6607683ab0fca0e5643387710106463c3288efe81db0e5477e86f31dfa158c2e4834b01da0e7c90b83991ae9485e77e856301da3bec1d79216a3af127c8eb521b8b9248661a59218a01b0d2c80651b980ca45ba8bcc50f08fd0e562b18efd0b9203b41cf834b072a0e660388398872b46e400d800d22f235d477e85630b920d2c076839f18f231dc77d83af1dce16941be837b0a1e0e5424c849f0d5613bc1f18588872b158c1a58efd01da0e7c1ca5219873e0e628bccd7501da3bf48bc85a51dce0ebc77d51798ac645e477e85c901da0e7c10985f4a373158c076839f21563bf28bccefd0ac617241a580ed073e01f41cc50db8a46436a2cac47702d9158e2b191b91df9158e77780ed1dfa165477d83a9074235d477382110b8e158a434c01f01c1165677780ed1df63b842ca8ed7075235d443485c300d21234884d16f232d165677d80ed1dfa0ea41d08d750b2a3b9a3e9c87b0fa60bca3bac78d109e1dd2076c0ed22f2442290bd1cb1dcd45e603b8e0100e245e21cac5c90729479e2f48588a39717248f3510981da44240b591caa42b03bc907c461007604328e5d1cb01d947ee32c86c8a39744240b091cb1dae442402a8e8f1aea3bbc2e183431df612341c687e510ce1dc490251e5805a020a8bcc0e71ae94426777917900de01b402a8ed70b863b8474783432211469e24691a6a3bb09e4232810ca3a716fc215838aa2f33bbc02a91d300f23b5c6ba81590b86393c0169178a3a73b8477780551d1e3bec24691a723963b5a8d3c343234d472e8e58d74a39b393c7708f03054609e42328a64a34f170c8d38484a39701d48d044858556471a076cefd01da35d48ed80ed1aea3bf40b5815f09091e2677d8ee71c9e11847708f030546120485044859dde1e241e58ee71df602347708e8f00ce123424291cb0daa474a8e5cee11dde1e240468e8f090a3bec246806707963b9c1a191cb232d121615482ab0909472e1c4858b23191e264348ee100ce) (q (ReplayFast.packedGroup 6 0x167c0e2505188c200ec8288360a58f169c962c04303b5219e1e28866a3df16948f752c3a50209dc40e52c1807a4a0482b91a2a57f011c0958173031613ba3e7c6a30d3a098c3e752bd8ee2170c91c52bb81e609ba91bc075246d4ae60cd886980e621a40ab52b78b8a1bd42f852b580ee42428ffc03123fe468a426c02d23ca446c42651a788ca469a91ac07524694ace2de86dd21ed4ac62be86a2a55f00b41d79258a55b01240ed41c184ea070294cc5b325314aae3d681c6a55319741374189808e0622953c5b300a2493a952c1f9109e47b2951c04d0b620a6c0ee52a1894241f294fc59303894a762d9805106fd181e04d9022845f181c117529b8afa15b4351529980a246fa94bc0830ee642c40e25241a482071a94ac3bb0f1148260399208a527167c92c52918b3e4402947c5a5078e1e228bac04f22e91e260258788a51b1fe43f95251840649421dec5a507794a2e2e0917aa51306148af5287851e077285fc07d217d4a0613b9280a50b168c37a85eea507167c88252798b9249e2940c59d038d49fe09082a0a4fb0f8c305481d903a0b32920d241021949ee2309252a4f30f04153527780f249421dec3bd06f549d62eb81f8a4e70fac21c5271807609d40e3526f8f9a0b42936c06505562a1a935c5b103b942e601e83a3038e42e48b352698ad64272933c31d205149960908ffaa4c7050407d5261841e010c0379250a4bf00f42cf925904ea072292ec06924b7170c8bd525988c20d8292bc3ad24a5495640e82d0a19f433c1c652538b3e440482b8360a4a3172c2d3924fa3da07e40ee884f03b549362d981dca4970c041205249808a0f2404752478b66076a8edc07123b51d7e77f848d0ebe1fa2922c03b068203bc43d9214a48701c485552418f0e1eba91fc559088148f63b990b12201109e02d91e48843108426b8426873b1cd41ce523b8b8601a491cc64722f548de12785d1211948d61279044a4671b4c918c4530cc203ea77fc0671dfd48be33e8588a45b151c915c75d106148a6131829ca44f17540fc522584561622911c0fb004d488623c837ea35716ec2c891aaa43f15d431250f38b9a43ca90cd03910d9484e2d085f0a423118425f52058986413c1ae51d98b46171c37585f0a3ab0cd418951d3a14a1fa28e6d03b0da5471e2858720a38b173c83e456180ca15828e1d2110fb14706283847ca36f142420e51b38b221b740f44117822e03ea8d4c58f0db2177a8d3c59b06c14686022919f8b4a0dea8ccc5c70de617d28cbc48d23714656104806f011d46462e386eb23f5463e287918988fa139420f51838b8646e28bbc37b06f216bc23f517588f24002433c07110cd45be0b2847ea2d717142f951638b8e17ca8acc6cf0d920ccc8abc53d034531d61f280a298e731cc63a84eea26f16842f9512980c2487288cd1af21b9423e2e190cf211d44362d5837aa21317142fb85f30e8a40e2879d03b0d9143be81c90fc873b40ec1ce50e18b8a4252868c2a90da5433e3f687e522f541162e881f890f71e1c005486f8bae0e6a433c5c90735219636e824490c317348cf485b8baa44da42cc3ab2311215e0db91568f6b16fc3da484380d2469a3c4c3490f110e561d383949083016c8bd483980ca434241bc349233112160348484905b06bc867482b8e0e43ca414c52907f906060b78180832305c40c8419782e2065a0e1c1af038507060d781c0838f06bc0e3418382de060a0bec16f02f905fe0b7817e86b70d041ad435d86820d721b1c34106c506660b88198832b05c40ca419382e2064a0f1c1b103c50e361a1838c83cb06c40f2472f8e061cba398c7030e61209e38090448e271c04389438f86860e3a38ac7010e291cce38187328fb30eb48b7435f8dd20d7a3d4c7d90f511e763ec879c8f031f643c047bf90721efa403c839106d1fee41c88068faf20e43fd47638fae1d8a3e8c7d70fa11de63eb87788ec320b43b0481f905a207a3f5c82d0fd51e3e416878e8ff3215c3fc47f190ae1fc23bfc8570efd1fbe43287ee8f8721943e1482590de20923aec86f0eb90bce43782f28fef21bc3fb465790f6195a3eac87b0fa9088643082208eab219c3aa465790b2195a412c85b0cad15a64218568904721042b444d1904e13423f9c82909a11f5641184d08f7f20ac268475d904a13421f0c7f307c10bce3ea82f284431efc110400b8eba002a3aac75500151d863b0800a8ec71d8c005406380c6474a86ec069238d43561a59182854f0d2c15350d38372456285bc1b722c5424e2cc81c4a11f01a489450758a6a45aa824c17521dd408e1a690dc8e4f1c1c393500d86924382805c34921a9400e2e590d281af01d406b40fb82ee03ea117c1bb045d1cfe384873e83f306e40fc41f7837207da1f4c34d07d106360b9818c83bf06dc0ef41dd836e07720edc1b703b50de61a4837886ff0d241bf460b8e1a182a392c7070e491c8e38387228e431c1c390439b86960e6a137c1bd04dd11561a78454834705d40d147298e0e1ca2782c31b20050dee1a4837a86ef0d241bb4efb80f2423a777c5d320193b9e03c91c4818b1c240624ee180fa41d2747c349216d380628a90228f13103c1bd40ed856e057c07646a7827a009a122c3ad209107ee3a8868b0e9d07a62de81b1223207a2076c2b701da01bc74781fb00ce3bbc2eb82452139) (ReplayFast.packedGroup 6 0xc465293ad0fb6191c3278d47108223848de8d4b19f523862e988e09a8f193c2db8d469a97138c2748cf719fe324439a865910b5351e4708886994b00c436b85910ee641941b0864f0956351c2db85bb0b7a00c42c8836108ae4ea41a58ca49a8f193c01885910ee641941b084571a8e1dc488193af27624ea26a3cd4b06be351a9d8c5cf0696193c3b886470ee641942c8884119494ebe02e838c91c34ebc8a788e0a75f03a45fe53ad80621f649d680e917bd4eb60748bd302ba020c02c8bd68b7316440bb81730b72177c122884720ca42c49cb8b95173200dc0e2836123462e8422b8bc9009a353e14d812a8b7316dc2dc93ad272e353a9d6c8e11789353e8a78bcc994b00c48e4836108ae32946a3914f1a9d32962d4865906be352c65293ab8bfe44829d4ccff06be33ea9d2c34906960f4a9d0c48d12b525660bb817912b2256c013539d8b5648022c2c17702f2160c2c25201881a0dea61dc17702f248025fad04718412b161d08d1e910f221c5f9904701ca308246ac64f1a79221e44382fb061a090427684db09d223549cb8bf5274201140218041084a11f45628c3b19860f349ce4c3b87e62b249d480e5208e3002562c4e909b60114020847d09da10940218bf5274a0fcc56493a918862b148488c3aa75305cc4e782fb0612041c55093a782d60a729d2c045087a330a562c4ed09b60d441d0842515894e8644388d5272e0bec186824117ea411c5fcc0e5172d2fd627684db172a01140218041084a19445f78bf517f24e845e98be109b613a45f5847d08c22b225fcc5c5079a4a145fe4bf597a62f645f082fb09b60c242748bf9054a120c5fa539781d24e5a9d1c17902ea038612780e0a52f036412c4bf588ca09ec55248d5861a0c0c46a8a9ba08e0962476c8ed00a201145d048ed975a010c63748d5910e0bec18682410c9a2352470c0e917e9235646a8045178a13b427184db09d205e40ba80e701c2308a46acbf509da136c2128cd907e62a6a443c8ed05f60c341208177060605e49d188e111aa09540dc8027110e4a5c3268bf4a52f05cc94b488782e6221c0558bf2a74723b417d830d048213b40bb830309b605e42128349004e06e412a88d4a73f05e40ba80e0a1ff0c3418190fe91db0bec186824111da411c9cf48e182ee05e447088e3004d4e865f483f319854e7e186830304a623529cdc30d0606190c9ccd04704a54ade91c87aa91db13b40bb84db02f206e40138349084a23b45f9817311c64a5e055888691db136c2768349084a4e6c47192972732136c2768349084a238c94b8be1007a0d2c5f285990ae2174417d861517fa23b439492b7250a08241cf9101172a1ec402e9186a52f16642b8834b0692174417d84db006a0fcc65f865119a2185467088ed0e524adc9428209073e2eb402e9296a73715c41a4939b11c60fcc63781db04064e763288cd0a7372f640ed8203273319445f748d582ee05e446a88d3004d4e5e0bc817501ce03645e8482b8a220c8441553958bae01f4953539382420b7c0b65391869e0d2c252538f8b5616a423d538d8e1a4e2e30284eea71306ec0dc8252a70f148c381816f09f21d729c2c44908f94e0e1148258a7030d241a6841ca6ff13d499d537d8d0a1a5c2c4537b8a464d049bcd0d90a8d4dde28f852316dd4dd62bb856b0d454dce1eb83d10b9241f29a0c32d26814dc682f8546a6df417c2a4483b819e065c3cf84c48f031e0441d536d87220f3a9b5c5af22ea46fc05a818ca6d31e7c2a353678a461494519536586761d429b1c60107d14d8619387248c0f181c277533d8a324cf29afc11905454d762d881de84b707b410941f185b207c4109425784b60c0412b535b888e1f529acc0270b020fa29abc11b08f94d5629a874526a70ce439f41f78baa07da9a8c4f7104d4d3e22880faa66b4cd4438534d865e14c439952f981fa4be2958c5a9256218a29a5c5010e290a4e149869ea693198495d534784c20b2413f534589e612d42a153438b6216b439453418a461cc299fc4b508d54cf61939066a6770f6c1fd5339888e12ac24953378e8e1a343925335901e11aa999c1f322a94cc62948730a60b14b4982532f90ee4b8a996c3190ce61c4a995c1cb04ca0a72985c50b064a14d43a1833520ce1cfc30c930aa653088c19c8258a64f14bc1979304a64b072c14e532384c60a82990c68b262d4c7e26f8422a63b16ac8df531b8a624b7a98cc4e508454c5e1928747262b142c39247d78fae0fd2989c3db07e94c46090847e83330cac295813503320ac4987c7c70f454c362d7837aa61717348725309889a03ea983c79d10254c1631a8732a6073fdc38953018b5a077297fc71704794bf60e5829ea5f7112425252f98cca0a8297bc3db08654b3e03a8026846708cc189826f0ade4b3a8e6c5cd23994bd625784c4a5e70cbc3988fef032d4bc62e99170a5df02943068240a5db14bc09a83831ffe0662402c733100a10ca975c30704794ba6224847aa5cf029411f52e589fa19ac38952e38cd63c12970c80f08cd12561c18494a5bf0cb439852dba5b60fda96ed03922d54b6e3fc8798a5b3174c72747d78fae21d296bc3e909dd4b5643987f907f54b4e23f847b009e4432968c5a90d3e4b3e2be8624a59b07ac12952cb8ed610ba964c07b072d445e02d83a90b86020c88b838c838b)))) (q (q (ReplayFast.packedGroup 6 0x241466a803111aa0e7c8d8805d0c8e411c03a917b19392fce02e890519aa00c446a839f02e605e45f980e7184202f482383eb00ea441464e92390fb52fa623c8d4e97bf1b5c42c4af3873e48f48f24ac58b3a09ec92048d591aa3354482cd0b1856042a46ac8d5120a01d40378c2101ce2f02482c8d5158a2f040188af3193a2f0467989051a3d2bce5628bc111aa01dc60b4905920a318c0398c16958b2b1446a830d09c60c0c274806b00e201b41298cf318c6347c252848d15e52b165628bc1075e347a562c8d500e22b1467948d5910e2fa46978bdf19e6424446a4c2b8096103c8984bdf97d234bc6858c2f081e33541d18381061a0bec0b984e309d205e46158bc1007e02ec68f815f047a318c25293a117bd30be18682fb02e605e405e80c1009208f21c5c3a507152fa65f48bc11857411c60bc0e718412fa65f48887180700fc0474be9861a0bec0b98179041e071411e803f01752f960bb8179037201f40134be1847a13b40b984db02f2030405d804b08392f7e0bb8179278d2f6e006888697b30a3c23f4bd78a62065a5e9cd0f251632525e8c50506361c525cec07d24e92e5628287149663305c5f480e317692ac60b98175035927a695b909293a7453c8724959858a0aac528487b90f60432489c5cf23c110ae2068240852717448f0410b8526042c07280e71729042e14981c502162e545e8807700ea01cc5f28bdb17ae10ac5ef8beb0752210a215c42b17d624162469116885700b40b38bd282170a4c0748b97052603a45dc80e90526071403b8bb100ea2e942e181b1068601cc5ce8055001a0c3417d817309c613a424684a50856059c5cc80ef006645ec3db87bb21761d643f580a7071a042c4e9839f0742115c120931d1759237e379918c917b482c3c787bb150d10ae0748293173a12345d285c3176a071402a830d05f605cc181830917520b14155848513d21eec05587eb15622cc41c68241074210345d64293838a01b4037807100d610ac14988bd091a05ac0b288df01ca303460491831801237e5ef8bdb23062f4a45ecbe501ca304a215cbd701ca300a149cbeb01ca306a0e2d3c50526071444388ed011a22f20e2c88705264f1447688bd05f60c340e2823b039a30ec0e781b70b0a10ac30d85890696082c1078201039605cc2718303061213a40ba815f02ca420447b82c5094a255c44788a5120a244c4ac8107026a30aa0e2c88705264f1447688bd02ee05e40e281b70086083c013834b11ee237a0e2cbd908560fac4438293278a23b40728be117de07146524befa08e301a0e2c03d0b3e4f340e24be197b203944438293278a23b48238c0f18360eb41d08c1d215a304a5ecc88705264f144768be117b22fac5f78beb17c205ac0b28bdf24be2f4a5f7c3ad07422fbc8568be48857221c14993c511da22f4044842a91ef30bc47b83a3075a33aa617ccbf19a20e9c66548f79a3233ba215c17702f210ac2b88573004d10ae4438293278a23b445e830d02ee0bec0bc8c2f004e15fc215820f278510ae0bc8177185e009c2bf88870c5205e40bb8c2f004e0d2c61d888705264f1447688bd061a0bec181823b0402310c47b8cbf18f6095466c939f0856303a621c30d0606310c1a58cef061a0c0c12a8d33273e3074215c42b11f123de1a5830d0606480412a88f7074633ea900cc3b18f70c341818c43a08e094c8f04c2f910e0c3417d81b70b024f0a476c5ab008a0f2490048bd861a0bec47681b7047622f2476c2fb061a0a4c9e9804304764f3c4768041005205cc6178bd3186e310c94f83ad13861ec405587e1250530be27484db008211f402182fb02e60c2452789c3020e4e9c52348ed8082010c04084db09d223b46178c7b08fa118452753d382ee05e44618026a7a312344c94d19874234629e7d3cf17de411c0728c1ca79f4f141498887061a0bec18185a1079a17cc2e285cb18760954021823b14894f3682b9104a3bf17fc8ef53cb82ee05e41a48045004d4f263a08724a10b0c341819084a78f06dc0218026a78b2fa40729047182d4f0e11d8628a78309dc52353bf85be084a9decbcd0e2e2f2237cc2fb09b617bc2f986f904254eee68183af19854ee611d862aa76f156c0d653b5829a05b29d6c6351845421612a939e9a9700ac0188be0852705e40ba8d4b05252fe68428626953710ac8568bb085270a4c5ca830d06062a6c9cf8bf8a73709e456c539785ae0a8237cc6fb0df21c92149c8870bfe0a4c9cd9397172a03949d18b9685270a4c5f780e91779352e06c8d4aa73717149cd4d239a460e941d78cea9a4732fc1d48cca8527221c186817705f605e41498d23275a4ec4861823b0b714ec61cf909127624ece1d983b119954ec65d883a317594eb65da82931a460e7c1d58ce7256a4ea60738c169a470a4c6a383b30c9e348a67dc64f19ed0a4e1498cfb17d516e62d585b899f703a467d51e98c9e343a6a5c0e701d22f426a3c64f178933ee1498bb891c317348a74293910e0c340bb82fb02f20a4c9cb8b95175a16ac861823b17424a7c32790b1178a211c2ff88e10dae2f245e687170c4d23860bc817721862e842c99167176223845da4ca5a08e303a470c3bb212116e620691e88527221c1a885b90daa1b7436b88e109b613a45d48bc9179a16a41af86590e2e0a4c23e48e1910e16e436b86dd0daa) (q (ReplayFast.packedGroup 6 0x16445c780ec980f01a48474b8f807a2e3a5e9c0690f69190e3218bac8fc7469c13d81c88c87164402089050052011c0248b991742038492987b1216211943f088471792177c2d486d5179a1c5c01e859f25060d841f5845723490ade020817302f202ec11b80ed198603843d5864717a5038601e92908187042c061839f0082079c9dd804101c22412061c0e10186042c48280408187030c673810b056e1f8c9d442b780ee4ea2061c10b0082030c0708643180e00bc15b804101c2303e0b98179046e02ea603c02f006205cc0bc89d31a9631bc20a8c628c870384020810b120a190c0858c07275205d4606c075225d30261018bf4980f0c34181817504aa03749d446438216010406185a10bfe301c3128627082a08dc15b8041082a17142ff86431812093c9d44c09808210541f5805d192a31ec92d902725050ade04082b6980f010408580e102e605e405e86230175300600e912a971f441482b910093a70f1c9ce40e1801a0714024804b0052030c186830301c22e3c2e589d3180e321412c81f9040e302402e8c0d1802303c0418c130ee2440c6214c01801a07140238c00981b039c6064c139846461c3d84c0981ce304a603c00d038a012c69149d381862e3c2e5800d038a01042d085ff13a52e3e603800d038a010406185a1171e003484280e71811301e070800d038a012c061804100b6348c6038c1d0ee2191c945917b0b8633da60ec0290105301e00681c50b422e3e2ff85c513a72e3c2ff8013002a0bec26d89d281c300340e280c30102010407081e117de011c0258cc3187e012c9dd805b009200a48f2877320ca03b49498d028c83004c00a85a105f6136c2ff8641171f189405b862681c3030c00690ad180e038406185c9001a071402480470096010460e8207171e3452611c59f24e130766618c3f01da32b492f8d02980f030c0408041192a2fbe2e4800d038a01242d083c1226e17bc5cec2e504250386006921b0187010408580c3073e079c9d980e08ecb06dc02480268187030c070c10b02ea038400680e7225e3072070c041120a341a061c10b010201040b9817901c20d2c5ce8029006200bc0168be518f61d940618c1b046e0ada5cec0e102162e745f78c23180e2fbc1a58be52746012c6074c23821603845ce8bef0082308c60d91e89847308c607c0e7181d306e2d5929497df010463d800d22612e76070810b00822e740068077120a4ea25cecb9d01c22fbc603c04112270c34181939912252fbe0738bee973b03841a5810b17ca0124603807d01020c3418190471739301e1a58be50092011c03e93a31802039c603927b183530060738c00973b09645ce8ee105b20872611c0c717df193c27684e309b613a48238c228fc705d4897476598de30dc2d68bf5046e077c147821a81c3042c64e80e1005200c4641804081c30204020817302f2038405e890501762fbc11b87e30eca0ada5f7c3eb189231ea070c049001a0384858882d01ce2fba070d1f902f205d402e805b00ae32440708c128ecb1d944164c9d8216010427684e309b613a4073864f1846343c4828c85801a411a641d13118f7105420d8cc298c708dc06146418c824392624c591220921062e188408c8317fc39a86409887301c0318c8498570eec60b4c21a0f61c5260bc40d1d1d2fd60248bf4971f168437d85f097172e3c31a8b8a97eb16b411b81da97e7003401f81c49783017c9054905882a44c246ac17702f215fc2c08026910f1734321404191aa342c4438bc1078633cc1e68d2f0b76347c4828cd517e6320c2cf839f00821f6c8329103108e3bfc8b38c630dba058c65a404191aa342c4438bc1078633cc1e68d2f1a3e241466a8bf31906167c01e839f02ee05cc1b0925908ae3124020812b02d209c465a86dd2171221e68f888719e601744828cd517e6320c01e88d5073e138c2748bf518c6129404188d50102221c48283d319e633545f98c830b3e00f41cf82fb09b61dcc3b89065220647241b08eff1a82115c2df85a30cb21bac8c88d3d0d3a1cd48334bf5910e33cc02e890519aa2fcc641859f007a23541cf8159189249645edd11b23c9221e4828cd517e6320c01e88d5073e221c0418bf518922fcc64188d5120a33542cf803d073e0c44276817702e6138c274877320ca42c41b081c708ae09c409592bf17b5221e5fa8c490696015402d8c9d17ca011c4434bf59a1623541e08d2f1a3e241466a839f109a015402b8bf497e72fcc0068049110d2fce4828cd511aa0e7c6858bf31a5e0f341e08bc119e600c402e8c1718424a8c1018c2b0105308668588d517e634bc1e68bc1078233cc02e839f1892308410191e518574af464e4c2197e634bc60b86eb0b4e463260bcbf31a5e23546858d1f078233cc1e68bc1073e241466a8d4123921f8c3bc805d20ed2fce0db890519aa2354685817709c6136c274817917e62f041e18d1f19e6305c6a0847b08be3084043815b004e318c9c893d09843342c46a8bf31782347c60b8d410dae241466a83c319e616ec6104c1791aa342c5f98bc1078633cc2dd8d1f120a33548718cb50dba305c610c2451891305e04692a297e7241466a8591036e23541cf817702e605e40188bf319e60d2c0138d1f00aa213462480830ee641941b091c908ae353c6a04bf38b76241466a859117e6038c2dd8c2100ba) (ReplayFast.packedGroup 6 0xa8a9edc13d26114f6622486a0a7af029486253d5834a27da9e9c17704ca40229e7c50506364f3c0c053a781aa4e9a9e8c1d7023a0a8a9dbcf391d7e0aac7b041f9990605149db81f8a79f40dc78253cd83ae44ca9e3c0b3004d4f163328712a7870d949c24607830e02e430353bd8d3a0a829ddc0ab0ff24cea949c50f252545161cc9145276f01d4604519d8ad646729d9c0a5187d4ec618382f9061a48929d4c30705f20a7a9d3c0d3004d4e8e1ea840d07a54e862f686fca73f023410c539d853e0a8402681daa73709940135399863a402481582670b114e5e2878365240211ea9b5d33b16ad496628b818c8d871b0c92c536183da035412b535984aa4be412c534b8e1213bc2e9865f09321b3a99fc22904b94cb602583d6a44b40ac9128312a62301248af52fd80ee0f4a97cc07523d94bce0e58216a5db058460452eb84ce0c4a0c8c13503214b3e2b7856b0d9d4b368f482a4a58f0c4c81582270b1149de18e9276a57f012c1bf52bd8cbe162295bc2df14f54a9e0358c08a53f0f5c1e7807120f94a4e1b2841ca52320f40e15283819e14bc0cb527b910e031293bc23d05070a0c1895275839646f2938c1270319496e31e8588a4b31af42c4525783d6023410d5253889611ea923c22724f9490e78280fd0cca1202920c63b24f948e619180b9205148861998312a43b089c305521b826a14ac0ca520189ca10728fcc615269547d60908480a3df0d9424051e9860e090a8efc2870485472635686b70b11470e0e5821ca37b088c11e51b386564bb286dc70321b534f628a8d3c97930e8c5e449138402244a41dc521107546c61a69358a3570ea48de51a789e64cfa426c3ad1099469601e9256a173167c85c51a1840649da8c3c3ad2385455e1d691b2a29f0e8c8d54857809e215a67dc69319f533662d78cd8993b147c64e47b58b3a1ed21c5c05d071507c604281f0a25711249ab511d8a624bca88dc31d25f9109e1d98426838300e40e05117807a494a87fc03b24b11c16030917a8caf1c1432b48258e0a2092110c1b304410f861a283e0a1d30cb49984c7f864231fa61fc31b187d42de01e9282a11f13f499650858b9247ba83dc3af23912fbe01d91a6974b16b45f7428b85162e925ccc5af17312f961a58be4a04f014492350138a324d826a7c20f258d352e1e591a090df01f44374d4780a242da6a0c70702e60c9c394861d0c2e13bc22785889a7b1c1c20683ff223a419a699c87919ed34be99390d90a9533de2988cf69a3f0ce431e81ef2081346627a85489a173a3c0f3823a824b04940c64cfb84c6049c9cb4cf7865e1cc2679c31b0a0a1e547fb818125f23c12677c32102421a641504ce783d6455266cc3770a2e4daa60ec50318393356349847e99a3147c5f6c4f90a8d2fae5f68beb09dd32fe8748194996b0c0417a823c90f7024c019887a995b151c652d0d90e6132762539012992b0cc49664c9189a61374642c6932621320e0a28333058931fe346872298f70c1c17b81cb047931be12a8259012e4b3a631c31d25d60a7a621c31d05c2072c97592fc987f14140c14c3b86722b7261bc6230e4d3076055818298371abc8fa4c0fa28e345a604c33b22ad2fbe024823703bd105e202841709dd2f2601885910b76020c42c87730ee24194881836109564eba5e2c19d067203725dec52f1ffe064a5d4c02f0b2621625d2c0f325512e8602d921c9733013c9104b978796490a54dc5d523d9244e03785d5254d1d960bb81790ec924162e7863e91f316a48d247b584f6071a3bbc00d21391be645280cf12a9190e36b85de8c8318fc35892f083d30aac0f442b78d161c92149c40d0c49030e06182b7176a303c06182b71772042c020830d06063074149825304b219045de864317620d2c5f28c1b0052011c0248bad27622e6493d8ba08c87030c15b8641177a01045dc810b074e16ec482804b0c8519060208c0f061a0c0c14982590bfe094c60e80c3056e042c20a8bb90b42302494790ad0c4a2e845d68bb1007a0e84929845f27790a4e60e8c0f01860adc08580410df20a4c2e58c090eee190448247778b9607e41038ba902164a3c5d68ba103722e5c5dc817702f22f1454d8bcd0eee2ec41d088f924be009c0238b988eef2ea49478bad0b962ee417d84db061213a41a58be50782011c9428b9908fa0a745e4846127350a4e06182b7177a351c37c829300811be660e80c3056e303c5cb8bb900822e9403086f91762244c5de83a70f6a1ddc5e2491381860adc0208bb9183a303c5cb8ba500c21be45d8810b251e2eb41d087b523be2f1237cc10b082a244c5e2864f177a0f041a5817702f216842e48bef11aa009c31281b70df130760858041001a2412607c10b0082411c006890501860adc5da4bf399ce330c1d08d02856f30740e28bf30082303c15b839f2262106c1f5890519862e3c0764c1d810e0ade0858bf30082241460781e7183a30ec02a807100de03b461b88f70b8a0ada61bd13107d62e3c6614c1d80822fcc0f38c0f120a30dc61f808f183a0d2c5f2816b04293076898804107d6303c47b8c1d18fe33445c7c59f171d30fe5f99131008205e40b980bb0c36241402a806f00d643fc15b4c3780822fcc482913102f205cc05d86210bde1bbc0b984e309b605d49db47e38b3e00f43f14c1d82e605e405e83eb1986))) (q (ReplayFast.packedGroup 6 0x4a61b9812921015206287842509ca120aa33d46700860a7285bc39f216d4cfe2bc85cd267e009aa3fc5e90df951f61c883d4a8f7169c2d182a2a8f3095412b82291fe951de2be85750d9d51d6224947386ca4202a38c0c50dd21d4aa37c5a90c4d51b62ea86cea8d706ec0dc8254981b09646068254a8d303649c45467853a51540ed546580d644baa31c5ad0c4d473e38691cea8c31124287836508f5517e2ba862682a7054c0a7802680f34f2403c8252a7fb098c9fe4115822a2af2a2ec32b25054bae38592eaa8b7011c02482a2a793096412991ed8ba247b2860c3210d1a4f22117c50f2181027604e822ea8b314640b9933d288a17fc06254578d1a1d0480954098a2a1c9c30b94448bf319642fc869c92e711442774123863e048ca04496f92de25cc01354538d26144ca2952ada8aa4ab414e5455853a16c4150522184c64882a29c1271ff54e7614f85ad2739501e08e9406a8a314ec0d1544f8a1e1072a26c53b02aa068aa25c5d30d95124e22384ab026a124a9b5c5d50d951d6e3ad8082a273134c23e41f989ce136423e411594f60b7c0fc811514f642360e5935e822b29ec16f8115063a29ec0e58ae7237a186434b8685127a24e42c481ef0b8e0852829c53d202d07e653d81cb022a0b7c4fb81f91c020a8c5a580fd0a0602ac9ea87990ff2414c306936aa0a707e453d81cb05be318a65fc44718f714ac65f41f994f6072c08a831d18f6188c8de811518f6188c18e8c37035a414c53d82df0e0e1d440fc908c98f706b408a8939127a29ec16f81cb18f618649be8ae703de0cdc82085c5042931ee53d82df03960c7463d829d023a44e263dcc7b14f5414e4fb8a7b05be072c08a868d1c020a8c5a580fd0242140c0558b6127aa1e643fc89f71696140c0b28b57087e0f6c1fb835106a6414c59e48058a5a2012a24c06b00de094aa23c1492665511638380c50a7a1734a05508d83960c7463d823d18c60a7411386850d2e0594109821d0b963004846543f86fe4a74025823aa8370c740eb941aa86f15e42bf863ea85f0c740eb9430a7f704b49fd53ed8b8e50dc36553d5815605fa08ac11515ce0ce45ba83370e5d4f1e0378a9aa63f0c6c60e52b78636401a516c6f50e91045695b943f127224f457381150e1228b40f9942e945b2dcc573943f022a4f1c5168b2906564c7c3188b57019e14bc94187a50ed610cc1ed8b4b27ce06b298fcb7315ce50fc08a822304b201d406393c7145a2ca4195831d28922da429581970f4244bc98f901b205208ec4fb935903b24f9c90f53c78e1224e449e8175288e40240f693c727da27da08acb75022a1cbea228a2c822b50fc573811503d629ea08acb7516520cb4573822316e6045412c86310e5e21f498f93d4822b2b9c5b98b570c6a0452a24c6b10a721d4c9a9544581be2d5aa1fd2b7287d510e06286f10ea550fe49e8ae704462dcc82082530c62031ca1f8a2d28921c24a218b5700e614bca208b290656512c3d087a50f2a1dac21983db16964f9c4fb9445187e504c052810aa7cf0c749f354499fde2dd2a1fcae70446094c8208939127a0c740ba80d501a65124384941327a607649d3823d0476011c2d4943ea89324f449c8ae72082088c12980d50c622dcc5ba9039022a0cb459485cd289104565ab852d018e24e449e831d260a201443e83db263e2d2c4fb9259024604549d3544ba5062d5aa24d42f0e161c342c4544782ea088c3849405109e4a9497c8079181151160068017063a076411e823b0c4202f2a21c223063a1c2406c9047225e008c11d81d928253fbe1978feea63f0c6c98f544184c60b12953c06d254d4f1e1838265278d50ce0529432a7d70c6c28293ea8e6f1b3c39b92faa21f443c38853ed83960c7418d93ed22360a7433280fd1e0a40dc80353ed8a0a0c6c1838c7b203618349f6543f863a0a8c15081d7273550f66138bcd01c62ff2a0ad4151ba150ee2e386caa65f0c6c803879d265d50e622a84eea7f314ac19790e9026a4fe2a1bc56f0be10a1e1438312a86b03f40b654338eda30fa679c31b19e550c601f823aa85f213c9e981790186042c013860d016e30ba7f7c22304a6410406386311fde2f5aa16c1d918c5489e0379226a857096412985d1285301bc8f6542782ca0a729e3d01b015a4f1aa12c39f0bbd3fbe7f7934ca8474f948e454138672504aa10c4630e25507e22f8f4aa83b0cdc804541b816608ea938c51324e1506613193e3283105f607e80a502f95066427870d2391505e3498121054547a618e91e9053950560718d86a82718f431d939883a71a440e982a2a8231394252540f866205d40a28c830626091c604540da3a230720fcc33506420b541318175190614f481583130baa089c0fc911b0e32405c9be540ba02e4392a04c1d10539501e0e882a2a80b0ce431e85d504a9500e19c853d202e16249d3863d04b9500634c91eea7ff10fc7b053fd83d6320a9fdccf727f33fbc0ca53f789aa139421253f5866e41229f9c12104ca4f6a9f8c15f181206b29f7c1bd27354fb605293eb8e2a4fa681b8c3ea63f3fdc3ca8505187e1c54052860d24cd4bbe269931e99e73fdc3ca831d0a0a33cc61f8715060e4bba9f3c11924b14f96386822706254f8e18e81d90d220a7a353c1430d4d4f86035808ea7bf176410d5259817249629eec1d90d22) (q (ReplayFast.packedGroup 6 0x1964818414faa120cdc11181eb05b632546739041286e053c9d35497957a2b9c0798233066e088c11f9497157a2b9c0798233047e0c943a783372a2241042ff863f0bc653d2a88c24f2a220b94a8655118bda0824a87c441140d543610e808d13d711047eb864f1f9d08cea84832505ee08e411a823313d5542619b857b0b0218fca3549eb866e088c4f594ffa106094c0f7903b20921b4a5cece2d01ce36a24f5c74f066e2ca44f59041286e53d42f68441173a00fc9d38211027a4edaa7ac2e5042927ae12794f50bda27aaa7ad509292b02344f5c4411faa19347eb423383d60b6c64140f3957a2b9c111823320520cdca4b8abd15ce03cc3a88223046608ec0e681b713d624f40e7833702ea4e9ca7f903110c24102818c1cf036e0804a808b19887e281e6f380e91b5108ce0ba8ae7066e2af411182330e0e0c4c81580f3022a1d4461b94c90c32187c5d28a07292a05d419b8707062644cc21f94f50096011c0768e7b1f0a1c947ec84650a222c62503c33703d627ac820803f0c7e171410b423381e62b9c19b8abd044624e45039031237a525c8de8115127a05d419b874d1272088c119903d016e186c9d394ff2a02162482085c5042a54160b58216a0632af457380f3066e24e4503893d039e40c4841948da0762182818cabd039a2b9c0798175066e24e4503893d044654349d3904129fe40c2503c33703d6410481c89eb039a02dc78191bc93d70cdc0f59041140e5412079cae7066e05d455e822301e61c1c189902b13d640a411d8619039a281ca469495a1065254129548d822a05d419b82230e0e0c4ca7c861f0c3240ac9d394ff0b1207bc2e69040940f0cdc11181eb192a09a4a46904093d7045419b82232a1e27ac841825303de281c30c863e940f088c19b825302ea1c1c18991bd039a07fc1008a071c0202f400f950b8cc209ba503d2a9051603dc0b649ebaa1e05d419b82230e0e0c4c08a80c72a16410481d826f002244cc61b86231c0243ac37a86f704362c2c04080a501d61dec3be88790f2a5444503949f13d55446a528b60aa17034c08a8175066e088c383831329f240ac0f7950d237a188c30c861f087e44cc2c483e929ea03b402580470cc6544438e950aaa230adc7ec8f851cf6119458cc27b1631543e0ba83370e0e40ac111831303d60b6c64a8269208253f4a46d437274d03ce49e80f3157a2b9c1119029066e5234a4bd497210552363a78abd15ce088c11d81cf20520cdca87843f0c4a379c2ff80e9291a4102a87c22302ea0cdc0db81cd274e53fc0e795010c364104a11c5cd0b1103ce55e8ae7284603caa86c0d501a60cdc0ba8223039e073405e802729fe5402a84c2e5043903ce49c893d0e9e2b9c19b8abd0446045407982332106094c21f903b207238b49d580e7237a52361008da884670cdc0ba9133087e00440e68d17046646f2079cae7066e05d455e8223207a02dc05895092106094c81d93ab03da52348de8027239e07fc10080f701e605b2a84cae7157a088c05b903d066e05d49d394ff2a024104a8280f701f203cca84550b833e13baa84cae7066e2af482085cd05ca541e369853b02da129404692b4aa0b0cdc0ba91cf2a07173431f5501844607bc12785890c3649f2a7fc70b29f709b41895423866e088c0f59041127a508c814823b0bfe06dc0e791c8a847088c64a80d501a60cdc0f5904105b605d4a7e9133207a50dca7d9422a9fb073401f8212a9f715ec2c0863ea847009c1349422a9f3160c012826ea9ef007c00880bc855f0abc31881e1208153d632e92a9291a004489954c9a37a1c8c83381cf0cba5322a79c51502ea14ec22486c709de0f8c39654f18d163802a77c31923f153b6a529037211d53ae0e68089043953a60db81b904290ade28882b68503041c14054e7807e02f2a6ec5bd150d4d367f9887917ae4d3406394dca9cb02340b654e3a9aa306aa70c39f0881535628a94d4a9bf0be460654dd8c620972a6dc1451811536632c86caa9af140c99d54d58c3a1a24390522f8a2a1c9c39286170c3a48ba412c82529a721f467b54d18b921622a5ac6652969533e34586fca99b1a2c39054cb801a036aa26c3332899532628886a28f4f1e9c4408cf6a98f095416c830719cd4c3e18d930ea98b09a467354c3889a112c137409d84960272a60c0ff020a1d8a5fcc5a917f152de2d694b6a97f07cc12953bba77621caa5ec5a703b952ee0b283d6a9733fcc5eb54b780860772a5ac1bf04fd52ce2d3823ea9631a3c33f925aa95f06fc11f54ad808605b2a55c5cb25f152a613d8f04a94f1a3c37e54a5862e13fc0838180a9471aa460d826f06e203cc2405035863614143ca8ff72069528698f903723f1486e195921aa06b30fc81a8714a93f0cb4982524d80a2493213ec7970f8609f2987c7951fee401c13c8f04856304d429582b1261e0652826c5a30d3d0a068268280a93b1a3c2c4549b848208f4024926aa73b0d3c1a4847a8cf71a3428a939c8cef0124023829c8abf19ec2af8676a933373c6c280e31c15525e12985ff292b07bc31f525b8c76496aa49c5d10c7d4ff616f93fca73b0c849ce8728a923388c6ef80e31b3d523e150804d053d52361298259286e4482a45c19f202e4e9aa44c017001a02faa43cd330f255216298832f0329520e19086990a221ca25ebc32f17ad) (ReplayFast.packedGroup 6 0x2d3a9cdd02b27360c4aa50c0e71b3d15de2bb856b0d394efe0e593bea93b15243cf8196a92b52545b184b3167d525625c84b516712e1627b84f509e62e12a38c4af094e2d8aa2cc2a10cb24ef6a2a93bca82b201c26250318a3e12426bad4a523a2486a5cac019001a04aa594c67f29392b9e2c185710d4529ee19d8d748e5f1444a66460782ea2ca40d142bf86361e547fb8c3f172a029481842818cde0a02079ca7b022a1cbc07982bf282a1c24573833902e62af41918223062653e4a3486612a1603e488a93290e7a181aa0ac72f066a03cc55e832315ce088c0a7863b192a0afca349415039e24f4361541583e244bc11d5409823606329fdc63d0d9d447e5d0911f084d4d862d8869ea257144c8954c138062304a91ed23d010538ee7188e0f0db638ea71ace311c6a1b747074b2981ee0c4a0e9c2e103a5181e92d860716514af619d81730e120c9c8159458857f069407940f7857e03da854d4151c1d055e03990a902ad496600794caa3fb003c00680d8a34b405c95e84ee8e47187c3448722a2170f4c2205071a74e221a820c215234a084a6bac1750e1240aca044c378a724d4a07bc0f72a150ac619582b096eb144423d4b7184ea03b25abc13f29892d2e349927e96170c8c92c41258a260c8c059812493ef35d48fe49ad8ba6442a3cbc44706a6119a397c0f3034a1cbc5ba46e1865e14c49fd8ce684670c9461b40f394f606b43708ae7157a03cc9b0948d022a41c41028709067205d44d68223161627dc49e8b7316ae2dc418b832504660c4c12f904128e22d2c2818c1d0f321e5c3fc87c3267618348de81bf04fe199433787290a222d82a38c3251c0240f432e925aa08305d4111870906720c4c99490410cc2034ca4a826f087e004405e8dcf03fe08ea9b0cabd01e62b9c370870f022a2c2c4fb8df129da2d2c5b08753127224f439a82e50d6614f40ba932928e24d8437780d3294253ac84393db004d1b8637081aca81b5034941547f864a19f439254698042006ca344b29839e08ea370c115157a03cc57386e1165126b68158325135951161928312965305d419c82230e1224f449c8b73064a0c4ca2286b329865322370cabd01e62b9c0ba80c5127a24e44fb8115161637c45a5951105ee53b45b0831728fe2dc480f866d10e221d43e187690eda30fc07495131652081413086e104fe53fc88b8b3d06ca02346c8551383d60b6464155118672088c3848313207a198492d547f818a18ec60d94b105ca51faa87d17909ca525aa54c09f292d401ea549006a92f143c2129497084554362d786a2aa1308ec2ff95078b5a1892140c317050154162d787ce85030a04a5255019c02188c39a86c1248e1cb2a7fc5dd16e153f625586e2a9eb027c1f454c38c32187c36153a586761c240ba902b274a419aa51c01f0032036aa50c50f0e12530ca5183e309dd525e1b28440a92b40f4a80548d8e6a053aa22d4f904465014062863b0cc21624137903d039e007c00880bd04754e9630c9444a40b456c23f50e18a1e13bc2038482a063183411f4fef8b5210926f8c31b294102de05b823a81e703cc5ba4def8cc6114413742db864a188ca4d8e0081e703cc53d4233864a029405590290c462d2a079c0f3035908165858b7105922ca20a9c1eb06623fba0a7c1eb06624102079cabd01e60c9417b8ae7066e54240a78153039e08d410281ff208224f481d82d910c1081619b8223040a420c64a825303de40ec3654205839e542419b948d040a4e948204205a91a0734a84874f03de093c1018201127a40c49d38453027a067c36694d9094a466c1cf8a07087e0eec1f5820501d2361c6dc8dad1b221b6c22f8037240908166f8864f1bdd054e0a78ae7157a0cdc1198153047e438410290410bfe18fc2e29504840b438455e8ae701e60c940a7823302a608fca8482fd05ee05d40f781eb040a067c0cd816705b61b34a4a939100a64e9aa4ac5ab0d9a1b2c2be844f082e1892870cabd15ce053c1198153047e0cdca4a904121c20852a4acae7157a03cc192814f04660bdca468153047e54243a781ef127a067c0cd9497041253d49d385a10bde0e7c36686cb0afa113c0b68625094a013c1f59279292953d62d085ef073e1b3436584510afa1294312927923960faca4a5497849e5432a46c33703d6339c820815521e508cea8483370446420c64a948c82a72af4079814f15ce542417b833702a608cc820948da0724e96a1b948ca34b02342f7423395ce2af407982f7064a1d3c0a781532a1208cc103819b02ce0b6c9d280b7009610fc0768fcf1f8e3e1473d846123494e9649e93a685b707bc07d84530d9508ce573824f157a03cc17b83250e9e053c0a9823905fa0454119893d05b602dc023843f1cf603b47b0827516150b6e899824f2a120cdc1118c6f027a0fac0f7950902ea067c16d93a50bde54041cf84530d9a12948e5949581da2e3c7c253a58ade1b2a16dc4410826100c2f584ef08a65402119d4950439054e0699509066e07ac820943705b207aca7e815319cd053e5738abd01e60bdc19b8223292e07340a794ff15ce2af4079832505ee525c0e6814f04660b9416d8ae7157a54240e68337208250dc9d38b290e9e066c9d285ed08824eda9d2c19b2076086c0b285cd0da61144a8342db864a1d3c100950f040207fc10193a1274a))))) (q (q (q (ReplayFast.packedGroup 6 0x118c5324f1d9ef20ebc7d74f119c620ebc70c4ee59b523f1c1d78f849c1f383c6d683a51f19383e1d083a91b2137467e383811e21361eaca8f0a972f2e5c77c49e98abe171c7b7839f0be63dbc70786f30dde3d9c2af89e91b0e0ea47b08f57252a56724f4cb97041e08247ab8ee51e3a01a42e18f6111da4a3c7b589e91ba13dbe37986ef2b5e361cad686ef0de6383cad78d87172e3d5c2af8f670dd63dbc1e58feb0b8e1b542f982091e3a170c3af55af8dde1bccad780e91ba156be37786f31c1e4a3c7b0559d810242a493c8f60a83f3fec8b84feb88ae118c8df804f1cc9383e37986eb0dde3dbc7b386d51e96507c7f5959d1b0e41ec3ef90a501d2039c6e88e0f1ec2025c93c8f572b5e482475355af891a12faacec6f30dde56747b051278b86449aad6c15f1d4d56762af85c7079a17cc7f586ef0dd61bcc7b3941f1e96083c88b8ee49fd71bcc3778f4b1ece171c1cf95ac9f733d5c1d08f4a9e233e141d08fa48abf16942d085a70de61bac377855f0f9642c47dc8f6b1e223e54adc8fea9f73171c37786eb0de6162c2f385a70b4a56c4ad7855f0f9642c4ace856d2b823ee4776559dab2a3ee41d0803d1eae4a047de4fb99e963e6413b81c28abf56bcad885a50b421bbcadf855f1f2a0e847dc455fab7e56bcad885a50b4e162c37986eb0dde1b54aca95bb074200f47ab8fbd2502157c22f87b10c2a5672addcf4b2b763e62ae0c0e10c821934789526d8cf2159493655bf8b8e415c2f38e4eab7b03b47e28ebb29f23ccaad7c6d50dde1bac37985a72b5e1ebc3e68fe51ece3c2caddc27705a156be37785a70b4a56bc7c655b9807a4a02ad7c0e11e15415e2d286ef20ae3e3437790571b5a1bbc37985e72b62415c7b385e90b4e1bac01883a50daa3c2c7f292c3055256ba82bd5b10bd216942d085a70bce162c37986eb0dde1b5482b95b92b7636e46bd8d870abf00f422f82770abe4a02addc6ef0dd61bcc2c585e70b4e16942f495b10b42415c6c895b987520ebc7768f991e961b540178277038e4b0c3d587af0552191c42f86750aca3de477790c71e4e49b47575057a0ae36d41d78f94a0af1b5482b83a9075e3d2c7bc8f991dda3bbc0178eaf25860aa415590c71e4d415e30a8d7b1b72364422f80e1007a415aadbc27b1cbd56d62328e84ab6701c485655b18bd2179c53855af9f5e3bbc8638ec705563cf2a0fd41f1edd56b61d083af1b0e393c7ab55ab8a0e11eaad4cf3107423c9aad3c4411f8d569607e8480aac31494ab055a389ca135c23d55a18a664beaacfc4dd0ab5300eab18c02ab3b1f841b14ca58a463292acdc50f08f507260e48362ab3303b47ec82771ec1565e43786b9218d415e82b8362a24b4954940455fa24a157a9b8d37102fd565677c83a11dd9564e2838ffaab230c740e592cc9dfb4e3c312870d1df9474695b91d10329563e13182d524fd56363469556a9c71d04397861729c5562e2e49170a4fb185c93e55898c3a1a543945587865e4cc2ac2c51f095e151a99ad08f0ce64cd2ac1c3170301124e2958492a7ab140c9ea558185ca4e82a00c12128014d5e2899356979301745e451ab805e46aa391c3250e450646195819096af0b645ab540785be501a9edc11327b54906115924099f70c7c67d47b580721ed2abfc30d0186183417d8240aafb00bc0764d418a323502637d46b18dd0e261a08388984313dc610557b86da045c0135579865a2b6aa16c5a3285955de5408a6b27f2284aabac29f22ea0a72ab9ca1f21d228caab8d56f12b6129c4ab541785c6505aab7c4ad0966264aab6cac326f62ab2931c11124c528fe29185250a3e28faab5c5af06fd55a656d8aed27f22b92ab3d51f0be9559607380e51aad558e00b800d01755586699905caa2354442a4555f8bae1622aaecb65094e2db2aadc8310a911a6e23f847d0d365526025837a9b7f556c6b280e91b7d4afe20d92bea94308b43054daba942388a6c6cf871b1a55246d5555b81ca039c6ac555989ca135c23f555786421ca2652cca50a91555617f82f5053d554e00f8011017d552e0db954aa79b0c7411e93cd0481554628c8728a8b7516c899554f86362b02938c31f24e1045e2268116aa9b0ec47bd522182ea4882aa3c23726bd3e1eaa38f87074a3e9aaa5c1bb047955261d18d94aa8f0eac1d88f72aa8b13d42798b46aa874a642105541a8b64522931c45124c51dd63ba8138aa7f0c8438381730a320c4c1428728aa7b0534a20553b8b46169c14f55398b4a46faa9bc4f709e62d92a9ac9fd01562d42a99d05b0e2554c627c84f509e627faa97c32126fa1ca2656c523195954b628a841ca873099418582672871547e0db951e8edf14943b78192aa570dec0098588aa532cec25c8b6aaa4f098c19a82c4822f099408b526384ca498a9b4c52526d2064aa92cefb04ad280e27b84f909ea280aa91cadf183a276a963c31d258d282627b84f909e62822a90cb2d24362db2a8fc1b9042554767cd8fbf0756367aa8dc5ab06ed4afe2d592beaa330474029551782d2058c911551580e2010c04755118f3e0652a7fc52526d20652a7cc2ab25850a3602193e085070a3414151d58e12098c8ea54eb833605b2a66c5af0d390a9618e81d90b4608f4631830702ce0a92a38d47116d612d45af54cb828e1292a64c07300ea5102a62c4f709ea) (ReplayFast.packedGroup 6 0x34127a1c30b060a0b1438584e10e12139c25286d30b9a37741d38f418c9e349276eccb1074e32aa6e6c3ad198d32363278d1098cb33a41d18cc698bb31741d183a7199d317667683ad198130163278d4c95e3057c10782011936082c6598c6115e233c42e181651a36465c6234af1841e080425f820b02be326c6598c61073e2bc495a8c0495e3326c6598c61060a0e7c187825315e2301669a8165188e17048dc848721a92bc638687091e8112fe1078201041612fc57886471966326c602815f18c1301603282ab03c512fe578864704160804182830b02be0b1425f85bd2252323438584e10e12139c6028c5d18b2129403486d3251617346324c5d8ba631741e182a6991b01948bd44bf8402057c578910318a612fc76e8c931dfe326225fc15f0402082c646830b060a0b146e68849214a174c1a5870d0e1606dc78e8589191e16c465186d90e161c2436984871932117c25f4f418b9e1922578c20f0402082c4228dcd19361f6c5788cf10b8601a48bd87bb0fd6449c2438f430b9a3c747a08cd29e87326c2e1806922f61eec3f59127061e0c1412a8d3517a6307c06e819b18c2123468d4f418fb61c2c182870906161b2436982c51a761ba469b8bef02b6311a78ec70d0e1606dc1a485b30b112bc610782010e1a0c3c275831109c20c1426c84e7036e0d2c78e8cd3135a162c2d881cf1a3611ec69b845f23460d6c01b83eb17e234248c083c304a62bc278ec34b0e1a13ac18884e109b206dc2d989ac9e23193c66d4eed8c9e34fa772c651193d373638687092a06373276ec5bb0b7a324a70cc7090c89383e386870b036e0d242d99422984b19446124ddd8c9e33e26e6c64f197232843288d3f1b9a336c4768d109b9b4acc6924c259a4223b4682406380c6193c6124063a206191c8948ca100c6324a6e5ccf119a60e945df4db78b22163c66e483da53210dc94e47058b861c1441e80e09b6b01bc0218201011d361e2d795929adf18546104b978b220e8c8b348d38b7a177a434c6eb22b9219e38494129073149427b949c84bb17dcad8916283930c842859336806b167c0e4402993d21bac37786d5073e3fac014803504ba083c1048f391e4e3d0c79e8edd0b36117cad4803d2502219c3d787b1090e42943f0883909790976377802904ba217e7078f1d1b390976377839f005200d4772927904ba466c6c047ad81ce3862205c7ad250100d636a86ef0dd627a47f58029006a3e1442f8e190816039c6c8440b9f32083c7768277081656cc7bc485f9f3249e47bc8e0f041e361c13b840b82be3dac1558eae806b1b5437786eb13d23fac0148035073e0ebc1d0840b1dde37446ce8fbd041e166c22f8d87007a4a043d887e106c619e61f5843c88171b5437786eb13d23fac014803507420ebc1cf86790b36117c205820f1dca35c46ce82ab00ca078c3db87b920ca418c85292f1090e04ec25e80031073150493983628cf31b5437786eb13d23fac014803507420ebc7de8fd92b6636e2205c6d50dde1bac4f48feb005200d41d0845f0816361c75c856584ee1f22205c6d50dde1bac4f48feb005200d422f859b075e102c01e827725021f243d587af1d7e191c42f92790cf237fc2b2870488171bbc1cf85c71c9e35ea01ac39f1f1a3f947e380351c1e36b47d7927904bb039c7884035841e3c2c01e92810f56191c01a8eef24ba3eba01ad4f91d8d00a67f586ef006a00a479c8209217e3dba014c0351fd60e7c4f4855f0de61bac37780291ede011410791bf2b323f6422b86d50f92057c75f4029806a1bbc68a86ef0dd600d412e8fd900520e7c7778ebf13d2157c2e386d501da06dc94c8e8f08ae1f2413c8e7b22e20d24355849f081616223e4c2ab059a1f244348647107100a64f486ef006a0e7c7778ebf0556157c36a82770b3a00a48df8457059a21a63e587c910ba191c936464186120c0c162440b87c631da014c0292585097601a86ef1a2d00d61a4839f0abe171c947803524f2102c18282fd0e160c3c38686410b1254ac0db81b9081a090c12e88d2881700d493c928f0dde102c61380e7179a01c40e2440b873e00d42058035073e171c3bb440b859e157c37585c7237e0dec20583ff18ee507a167c49f25e100d69478feb13d21bac37786d51b6a21a410780351be637746e58dcd04ee16740e187ab0c8e12140af8dc6806b21a44768feb041e1b5437786eb13d236d401a8f431dba3d0413b9255212500d64348feb041e27a437786d5059e00d45cb42cf90d21b5437786eb13d235bc6db8fbd059e057c7694db78daa09dc8924d6f9fd6083c4f486ef0daa2e5e5cb82cf02be3a52434c8690dde4a3c6db48698dde1bacace86d50abe27a47f58db5251e1bcc2e38d9d1b02356c5e68bcf073e1b54109951f182e4a64747840b07fe0b3c6b881591ade45e47fd827909ba112c8d28f6b05521b4c92080e51ad653ac4344f6ba1ea4372167c48505561ee43e682ce9b6b4a3c1cf820920063dacace95af009e274c6da8db7ab5a0ea4adc4db59ab636d401a92c3055203946b592370c9a36daad7ce8b2b7656bc6b792550f6956be01795af250156ee6d695b981d237b2ad7c7b1230a46acad6c0e91bb956767f28db907523ef27f5c39f0abe458a7b7cda91f8e0ea47d24f6b9af63c2c1d48ef89ba337447d24e8b84ea09dc7454f6184ee)) (q (ReplayFast.packedGroup 6 0x2ebc1cf8bb70056409c2d9830f05fa30ac105c7890481080e101820b075a06dc385870d06961624213c5cf1e81082e10183ad07620e7c93480711775080e01581d528462efc1cf951483ab06dc2d39254830b0ecc676402b8056080c213818519e219246ee4185841600ac101830b09ce06dc1a585d700fa12fc2d681cf03aa2f0c32180e901ce2fc460f915f012e06149114bc780b244925e1cbc30c871c343848642978703a40738bf10da2307a5d0c6511a19190e328864f0c7e34fa25fc70d0e160d2caaf420b884e00ac101820b0e1a1c2c0db8bbf17660d2c2eb85890b5a19445e144278416109c0158203177e1c34384864f29262f1a213c02b0406109c9ef802b097e190a42cc40f1a11190e02e84270056080c669803101061dcc83286431a3641ec69b86e91a75190e3b891030c85192638687092925190e386870b0e12175403186cb090e07ac9d785bf0c9234d2213c02b084e12fe2ea8f1c85271c3438391ad0c9e34441498d3e884f109c25f86431792164401888590daa44a46a846438b2200c402e870b0e0e16c489288590ee61b54832869d08ae301225fc42719ba16c4015870b0e12194466b864f19b650dc9d542c38e161c242ea82c30da5109e1d585bb005607fc3858709084e32a48d4884522064ebc24380e917c6039c6088075012e036c0f581ef0da5109e01581ff075601745e49181084d018e385870900c5109e2dd91a91961018e2ea86c88057082c5e98427174e00ac647806319262f2464c406386961c34275831109c213640db89ad0b5a3b92015c42717a63c740158c930b9e190a015c427192e109c25f8bd304162e9c64c83ab07023c742db830f060a2e84015802d17ba30cc2078b9919460e544229103275e3bfc2438c530b9a0aec12a92b900c52e8621384bf17a6082c5d38051041a1c2c26c870709ce03a40738bdd1816103c8a49193253a4bcc11b847f193e4d842c68fea8c87193c6504427897e0b941058bd30b7a109c32188450c8e0794154910317762e845d982a917ed1846308835a97ef1c2c384944a97431c241d3920d224d1bde1d18bee8c87082c2138bd30c862ebc2d986f68fd71c2c3838e0e8def1c343838651176e0a4c5e146438416109c5e985bd0b22190c5cb85df17660e7c327941f178d190e36a8bcf0c5b1c1c936442797a612fc5d087b720ca109c85f8bd3084e36dc5e98ba10c8e211432183ab22ce1b5425f864f0ca21eec07487eb224e121c38492730d9a17341698eed174a2fda213c4bf17a62e843dd91850c8e211432183ab084e1fac893848701d2194437b839517f618b46a146f789d6138426c84e70dee458c6908ba517d5458e36a84bf0e120b4c3664d43974a350a37bcbd322ce163c69344278b661c2c38382910d4a4d8423c86f7084e34b2321cba10c8e21143dd91850f6e41945e984bf0c864a548b14427884e313a94ad2951e39190e3219163a17e36dc02d9163224a504e66e86d7199d458e46983b30762193c8b150bf8e161c1c14885b10d4a4d8422b86f719ca30162c883b123c5190e38587070c86301485f46438e161c1c3218c0585224d8437b8c048c8716f4a098c2b182e33f4676839f0c85504ea0983bb29a3194467a54138b660c3c17e84d909ce4a643c4847f048253e294acce90b9e3232901d41f1e213016602917b1a0142fe2c6858f1a86344c6158cfca0ef1e740bf462d8b661c3438382910396350c5fd841b0c59383e148936097432e845e9cbd31c1e12fc1068cd32826480c1058bbf05be00c464d805b0e161c1c9b08d37217e020a5e9d4d1282612fc106820b177e326c02d8d3525161eec8c28bd320ee334a5e9cc9b00b634d494587bb01d22fc43f585c10b664a5468d8cf11dfe2f4c63054f9851e351aa68c4bf041a3422a09c4bf041a082c5df941319a6508e1d78d1aa83f1c3418783050e12173c95a82530c91504e25f820d282633c499b82df1a8d504e106820b177e4f7e1d48d1aa4070b9425f4bd399360c3c18282551a6a2f4c60f807301d2480c5f853379e3a173c69a933717e208dc3268d30a66f0c3c17e80a5048230ac68444bf841612fc10d52738e161c2436486cb090e0aa488c44bf8b8e12fa936c7090e95465e58f8b0105922cfa894c7070e121d2447dc5591a0912fe0db85a724aa23ec25f820b0e1a1c2c78e858922521c2c38491970dde3402894d129074a1364273926d0dde1bac2f6847b12ae34b422f8d50a4db1c2c38491978d9205343655119a232449a894c70b0e12323c2e191290d921b2c24382a915e243748d793aea2531bbc67248fba32e082c0db8bbf0b4e171c78e8baf24aa1c34385858917662e9c386870924da23ec894526d86a22bc292ac70d0e160d2ca685237869626b28d1c58d10b12f56015802d17a92fa60288be8980f301c57ac63515e923ee18783050e1218c460382550c6a23ea8cbc20b27bd46064259185224945ee38687091209458e6768ccf1a4a173c78e51298c7e2f1a892c3b120ed42fe3b98d1b20ca41ea801c3ab076233027f5c6d510b13dae68d83ab177512fe1858305058a082c0db821b0b4e12fa7a1cce5074a2f3a578caf1177633b41d28cce95e32bc45d783a919812bc61d083af176512fe386870b09c21c242e386d327221622105c201041612fc1cf8af102be4b647a14dcd9b9a) (q (ReplayFast.packedGroup 6 0x1f6a465c8cb000e103416648cb8056001c926842b204e0c3c17e88cb253a103c12048cf9062152a465c69314f9231e2468c6a8417305c10541d58056001c926842b204e20f434981d5059a231c3838a97151618542ac8d44918f00ac0039027249a10ac14886f703aa3a3c16683c71e3a21942ac87da90cb32dc65985cd0c9632e23efccbd0fb71b7469d46f78dee156469646f7885600ac003924d0fb61a4c38387090ded1f6e0158007249a10ac14892a30e160bf4383830b25324a749de83c9078e0eec207840d0daa2eec68d8ced1a422f548d146f78e9234b2215c02b000e409c21585b317ba1364273847f253a0756207840d03a910ae003802b204e0c3c17e86f7253a103c21547cd8c6a353237fceff18a91bde0158007249a0bf4185927e8917129436641d5861e0bf41204037a54611ea003c6f70916001c0ea8cf10b8e001c01b870d0e12193431f8cf883ab075437b917b1a6a122c32680368def122c32880368597059461e4037800e1bdc6608cf5059633c46ee802b0dfe2ecc5fa8be7006e0b2c6788591030a1c1c38482cd07d63124832884701ca305491a8c93051a234c21b86d50e92340237fc02b17ea03a45f342cb80562fd45f385ad059603a45d946f78056075437b8d3117ea2fc407486ff177d1bde3868709120a1bda3abd19b283d1bfe1e195148def0d2c38684eb0622138426c81b71dda16b44d6448b8e1a1c1c5e9848b000e33a40ea835a8c231c3418783050e1218fc32285d104a5122ea838d0c86b7194468442cd8e1a1c1ca83425d8ca2312a003c02b0dee1f7c2dd800725462e3436a825d048a1ba4627425d800e16c438587070dee00ac95181f90d4a0a441c081850e1a138427381b7195209742528c57091a210c4678c8f051f17542c4425d800e16c401592a3036e061412e8c3902be0e041e98baf00ba47944638770800f1f7c2dd86f704ba0e040c2802b0e161364383870909ce06dc23d8db7000e504c66e85df108a212488187cd1dfe315c1ad84631872056c1e98baf18164ebc138828f090e32a446382cd0ad643421adccdd09ce136423d818500560bf41858a8307a6056c61c8163172632a2003c6f709ce136423d87df0b7609741c0818500562f24003835b15060f4c0b4848b072a1b5c422824522063bfc0b18c2c891716ec62687d90fb6440c77f816318cd0d6e22f8461179605a462640078fbe1bdc5e485bb030a001c22f846119762f2c62686dd02b643dc633884522063bfa003c7df1b6e1bdc27384d908f616ec12e8381030a00ac17e870706162a0c4658a9307a6010c003815b0542077453285ad06b632ec4328c4c86b716ec1a183950dae19a44238845048a1d5c83286111895001e3848a950e0e2a4c2dd83810dfe138427384a5151e1234245848918aa319c5c886dd2352001c423914f20ca0d6c28083db0eba205e43e902e8fbf1bdc12e8381030a00ac27084d909ce334c40b847b1a6e117c54183d30fbe2f1c0ad84a518c212345474bc7996634dc17e830b188e2e4e150827914c9205e12e8cd30dee0e040c2802b25462e340fc8c4708c22a0c40b83d2971b16c45ec48178daa334c623846102be3184246875f0aba41423f5c165188d1f7e22f859b07020614270870709ce05a462390ff0fbe1e1c8528163094a31842469211242a19b45c646f7830a1fac5f78bfb199e32c45c9858f0b761bfc8d48847108a212c8329103230a1bdc40b8c4502ca2eea40bc5bb0062478c5e393af07164414223852707b613ec40b48c78c8e1c3438588c70b12175492e8c8e97df349c2d88bd90dd234b215cc70b0e12175415c86ca8fd709741c0818500561c2c270870909ce346c66785bb0fd6349c6088bef188a2f742b586c9226a1b2a5f7c3810e16139c38484e110b632640348bef0fb6191c8819127090e1b341548a8698231bc469647eb8dda1faa605ca89150619cc5314c058e0e1c242ac874e97f7097468d4be3a4ba329a5eec04d250d097612e85a700561c3438581b717ba1784461858897bb169c015918c97b300ac3858707254607e434e4a5584aa2952165c02b0e1a1c2c02183cd011e171c600425d8056061412e42038e1a1c1c31241858596080c1cf818525322bc25e9c02b09d6136420f8bf5083906165e981850056013409094bc97a706141cf802b0bee0b2c101802b17a649345784bd389b2139c66a4185830a0b2c10187b9977e33c41d48f6a830b0b2c10187b9075606123dccbb3074e2eea324d00317660e8c5d742cb840600ac02182cb297a49343248c5d19e1192601582cb249a010ca5e82030c923174669464987462f0a165c649003a080c386870b036e0b2c3dc8cf10b4e25662e385888f731924036820318b201bc649806b182a00ac270830506162f4c0d182c705560b1450880cf14dd0b2e324827100da01bc4ac83a717a6326462f848505561ee43e682ca97a7080c1cf84d909ce317476e929921c62f624acc64900d601b4037802b17a6171c182830f04a605ac6308c9b060a0c2c4ac8cb297a7192400e870d0e1606dc78e85890b4e334c5e1c3a11a35192601580430c870e7c0474427998e34141d08ce884070e7c101864300565452101c20303aa109c66981d500564cdc813442784060e7c1d98649084e3c72324c649191e01f48488f108c93078490146438406) (ReplayFast.packedGroup 6 0x7400a808f0a360f841a583491192367c47dcd8b11a30e846c948c98a360f8446888c910621314472c3af151523261a487951fee239461f8bd1014a183421088c891cb0f841a485fd15163dea466cbfb256d22ae131831d2649220e16a953c8e7720c4262451ba9c20f861f883e1012a265ca76890a8907116c3ea409592ae2e2c1f0809509061cec5c8851a8e7715542ab8fc6890700540bd802312ae2e2c05e80950e762fc45c887a1090602ac3b187d7202e2f5429b897d12ce229c3edc0cf17ad1f5e68185591a511d8e47d8d2c8e77255c5c583e10a3737c44b54483869a0d3c5f58ddf0a9e37b21f0cbd909060fc428783e089070d241a78c1087e31414241851b07e202541a488310f2a3fdc5f892b7187e3c145e880fd014a199430694811265146e04a851b106217f63ca8ff7187e0fcc5e8451b8a0a120e2a4851d0a4a147c290834b069e22aa1f8c50509060fc44c94483812a0d244188bf118590fc62a4851f0a4625b4358897c87c3009400e8015004637c44b7409589062e3418d8505004a007400a834900460f8404a895d10620fc44c3896f07b6307405592da88bb1fe41fb409587c202545c687d7132d0f8604a8483171a255c282834f07c23c1443a876d100e4adc07e9473132e0fc64ba854887c3255c04a84830cca0f8419f88cc87c3143c9ce433f86960d242f6808d07a502562418b8d0a0a05bc380834d069253b41f883eb121625d42a4882f10621e547fb92b7187e3c145e880fd006611742318101014a18343ea8425012a17f426c84db0cca15fc2bc857106960cfc2c183491f1a3dcc28d888307c2241c3b182e311ca01a415195910fb63c8228dc34b06923dcc2bf8579085241e47c543f188ae0fc42418b8d0a0a05ec38783490a3626044ba854910621e547fb92b71e0a118c6678ccb202d0fc6282816f0e020d341a484d30a3a26042a4882f10621e547fb92b7187e3c145e880a50c1a10944c2845d08c61f541f889670afe15e41a583491f1a3dcc2148f8b0e7618fa4c2c34d0692147428284d3130215244188ff717a218343ca8c3f014a10944ae87d78fae25aa4c0cb8d06920d3c48594ed132e2fbc9ce49758a3e148429189850d62263a241cb8d063614141a683491856120c4ba8c3f0f321e543ce87f9106221dc2a48bd1099a148430683f71326513c4c492e5130125d60528483171a30ac4ab870f0ae20d342c18349133625d461e896721da1a745e98980987b2e346158483014a266c4ba834906361414290854910623fdc5e892e5186718342108c2d92ba25aa4bac505069225d44c484210a4218342a4905b17a1266e5c687d7185522ae45594cb1309264e2a4851d132625d23ebc31b0a0a35bc8fc8615099a1f5a241c483171a1c3c3a9499386960d3c2a492f50a4a25b4a6588a689072e34615831b0a0a0d341a48ce119ca264c80b851d0a9220c43ca8ff7090630fc5e880a50c1a109461692e5183a25aa4c9cb8d1856141438785710b060d247c68993185a143c34e899b13123e64231854b20be4ada616c17b002a0d2401180bd12ea02ac6ec499386922e34615850502f61c3c00a8023132625742878831017a15246ec85210156259a4c9c3491f1a12d426985710b06008c34e851b13263e6420993910db6057c0b0920921512e3661685590aaa2e32616c3491f0a331c6618a8e985726ac282870f0ae2160c1a4890b022a53b4413869f132e21d4240876d01fa4ada60ac7f907e92f4e3358f82971710dc5c54bc7811a17c25c5c509178d242e08a890a951f154c2ab90169327264c257899a92bb1e547fb9243256d256e29d94ca92af2e2c4ae850506962a3c262854917a61474292851f12ae22944ad814725f52a3e5c5834910621e547fb8a8f256e3c1407e86650902255c5f884411ef530465f7847a97f740dc5e84bf18f2a3fdc95b84651e092f661a4834f0a0e2f645f7cbe708f92e2e1a4834f1be2254c2848bc70ab22e2c4ab847b21022f9e33280fd279d2e2e2848bc7171a2e446948d2d17152f661a4834f2b552f563848535202d120e1a4834f0f2a3fdc95b8f0501fa19942414bd388ae13dc54795711062152428e85252722051c4524bc7869a0d249c0841f0c1a2e4e05293ea9723117c23093ce971b0d246708ce51717154480b4a8f9fee1e541a48f05256e199407e84630902255a545c34b06920ea47b84a8388ca0d8a4d6c03f265916662cc923c919715ac2ba862890cb016401780828fb706e42c48c01002a493a3a4c44922724bea37bd2bf1732063223ac6e90b521c5c8ae443988fa4c3423f442b8db2299a166c59922010a4e36c92c2841710342d4837708ea11bc38b8efd0a9e10e20eac03d06c106162e98836805701440038be52729001e0ea80071e3a082c0ea80071e3a00ac2e68d10805707542158caf00560b340038f1d0b6e493413885b3030a18c4149926f109110ae0ea80071e3a10ac68485cd191910ae0ea8d050056001c92682911a2616cc5ee8c4108c61364273847f25320b3478e87090b8a17845c58d10859b075468280071e3a00ac92682cd195e0a4468986d704150b3636e820b8b8e34220eac02b000e16cc813830f05fa082c38380070b6610ac38588cb0daa1a74015924d05223c741e3836503aa0b3443241d5800e0f1c46586d503aa1bdc38387090e92)))) (q (q (ReplayFast.packedGroup 6 0x1ae43a78951121e3e54291832d0e6221f47fb910717a2117c446851312650f8649e8349069e12d4020c93326ae01020c5c025127a1c3c38084f10afe15c41a489250c4a18547c48d1d1fc21d3c3a986b1126e147c2a1882f10623fdc8838bd1111a144c499844708ca1f5473f83ef031637a21a6c51700830f844464015804a24f410183f11292144449984b50a2a24940bd80150692008c05e80ab098a37b46ea88310e321e546f5846527a900961a68587004a0f34020834d004a10dc2ac801d0a3617f4823943c8bfb1c1c2fe451b8e0e005489885fc869b0d34020850b06921be420f8023002a146c31181ab01751be602087070f9a1be454747cd8afe15e402080950c7e142c101855b0a6e25d4442895512ca229431a87cc910b0d2c1a483d1011a230a402c2591531025628585350e86156a020c0410b0e080c2bc857106960d2444280950e8a17bc2f8808d07a1025610185870082221440285350afe15c400a80230ab6142431280bd012a25844a98893111d025600a8041100a008c1018587110a14d42ad8509017a15fc2b886250a0e0d2c1a483d1012a226c4bc899f0156374c6ef846102ca370a04ad13d012a2242449c6150156378a442c8050e1200742ac85fd208e248400a8023079a10dc05e943c900b05cc2868bd48083080c020857f0af218fc402898d137618d445c4805812a06a40d58885113a037c44947cd819e38a2020c57f0af218fc2b885590082189421b880512aa25940ba86351a9a17f2020c5550aa215fc2bc863f0f9a17f40ba8041100a05d444a4805886e25544b280df11491f362ac857f0af218fc402843712aa1f344b248058ab220144b388a7131920162bf85790c7e156440289bb12fa229e30a8d44900b15643e645878b0e0d241a58025079e155421b857f0af215c437c85fd17aa1c1c17e830f000e18fc312823d1192238c453880491c73bb469848c9834e223237cc01d002a44c40e2458786920d2c01283cf07a610dc00e802302f6539c2c38707038a17f22c3c349069600941e7843707a6008c0bd94e707c225e4055855917fa2ffc2fe40258406232401285870bfa1c1c4b080950356223a2c3c1750df1009610188c9004a156461380250ab230a42fe40258aaa161c012801d002a008c471888f01b6411c06c948b0e0e0f844b048e3803a008c0d380d89193080c46489650a6a238c5ea855b02e61d0c447809512c1238e285850d12c20f8444748c992aa15fc2bc872b0c6a18fc45ccd111a1e2a3c7eb4805900a25e2453c61511c52256011801d01b20d341a78805114e259c4be80cf2759201630a898d137622e43ebc3db0c6a0cbc06788048c8714cc2524427911a0f844a4420384060e7c2bc85710fae225421388f70c85225610183a1120e109e21394e08faf22541cf801d002a023c44a816b04061f5c4648203112a0d2c1a4842711ca3de41d6815f02ca3ed475c8e73041e082423095952b5225b413a8c23055612e440e48e586960d241d083a71f22057c0b282091d5e39a48c195a891930d2c1a48fb88faf080c25684b1090e22541a4834f084e23244d5816511ca11f44d8851307c21f5a4b6c34b0692265c3a489a48c870d2c1a48f71074e3df2101c96d0692080c4b5839f0af215c42f7834912da080c014896a8407260432188950406083c785896d130a01a44c088950c86080c104839f06923e346968d2901c21c143d58e310c8e4a2c4b78fe2930b260444a86430406082479e4981840615c42bc839f11ef1bbc2f742038692080c4b688f7074619447c448f784063f6c47b864d1fb923de1a4834b11ee0e7c2bf85790c7e10f4220850917a9104637480c484070e7c30680c3082210541014975803a008c8fb4411869a25d4208834f0c1a030c4c084ef073e43224c0c57f0ae21c1c17e830f000e08ec31349758c1a030c1cf82038ae2080c4ba496d869625b47cd49758bfa110a4b7c5870afe15e42b88025003a00542c18023088210f406d80d90c7e1424125940292db0e7c1a58ced19d617f42204643802a0074321889492d73dec1d18fbe9133505443a4895873e225444c495d9f0e0ea41d983af1ee9255e29c84ee92170e841d38d8e91cb1a2c485489991ca226201ac03d0069242e1a4834f16e92326ab789a50952265a44ac44106920d2c578889511ca23241d083a9175a17f247dc3ad1b2d232644a88e506920d2c57888c9176217f2464c89511ca0d241a58af11a4617f244ac34906962bc444a88990bfb0d341a785fc9133367c1a583491ef60e947cd489586960d246918bb88faf0d241a784ad095222648e088948ec7149419595108a3714249c043e187c2146c213cb8d06960d2421388c917e615643eb83a119fd109e5c6834b0692109c2ac876307423402464c34b069a0d241a78a8f1ba217f62aa855109dd146e1f0851b119217f447d890786960d247b883ad1f3a0e7c2bc8571005217ba47dc3e111ca0d241cf857107420e9c7be8211041e08247a380ed1e3e01a447d8f81005243f247dd28b0f6e42c43268bd110ea1db40e092b691cb23941a5834911f517f6483851b119217f41f0834b1f360e946cf83a31f7e083c076803d04223d6410483491ba230ac36a86f502be56f22fec349098a20c43ca8ff717e217f461f8bd1014a30ca483c3490a363dea464c3e1073e) (q (ReplayFast.packedGroup 6 0x1d2a0b1c1631a7607a4379816902c634ec1a78d0103d234b41d48bcf042217da0b4c1631a7607a40b484870de60ae40318ca6857307a40b18d3b02d21bcc15c8d4d0b8a121c38587090d910ae631881e1069e340418783050e120954603416982c634ec1a78d0103d20e240b48d4d0b7e0ae43f687e517c613842738ee709490ae6893838d194e019c7738c6a82d300540b18d3b069e34040f4800719161c3438587070b8a0aec4628a8922fe16246a8858b0b4a33943f18c4f084e1f9c8938ca702d2415c15c4427807a419485881d50ce6071a1c4c1631a760d3c68081e9150a0aee1038ca70b8601a48674163869e340469683a703d21c2421382b9194e058c36682a90576231c88c4163869e340469683a7000e322c0f484e109ce121c252912702c60e240178bce884f0e9c2dd80071916164c36a86ed0bbe354442388452162440c3da8eff189e05746354389800e322c3f390b110590d3e0f482c70e161c242e98eef18d60d3c69d89e905720fc43648ca7090e0194213838905b247aa1c4c2a91a5a07a40038c8b19ca167c1c48167189d109e1a78d3b1a5a174c3de870d0e1601c46008bcf0b4a0ebc672434f8ba60d3c7278bce869f3bbc63581e91a5a001c645802f00b20ecc04187710c8e0d3c36a82b917ee329c15494dc869f34b47778c6b000e322c01783b300b2020c8c2884b0b26234c8cd8ca683d3001c6458cbd069e2f3c21384bf0a2e34ec2c985711a022fdc7778d2d18d60ecc02c81e9194e0874acb4571800e2ea46454517802a109c65e800719161c3438582fd0616171c1f8855f0dd600a42c48d51053e09dc48144bf8daa0fc43ef8d2c884f0d3c5e785711a76109c0dc85171a0212fc0038c8b197a00bc15482931aa216bc67283b10b523514437814d18d601642cc4571884e06e428b8d01097e32f40038c8b069e2f3c01785a30b4a354467292810f621f8483d8d2c8a2f005421381b9069e32f40038c8b0e1a0c3c38582fd0616145c69d85cb0b12168c2d285a12a7635447a1823d04ee2a7a28bc381084e001c645834f179e1c2c270870909ce2ea4214c6d510b5109e154800719160d3c5e783050616329c1628eef1a0243743dd9185235634b21f8c70b0e1250ea1a7c34f194e466c00a81b91a5a001c17e870d061e1c2c270870909ce34041f884270baa3bec42d858904121bf42d4823d1565109e6808d2d197a001c64582fd09c20c2c2738c6b094a12340b28c4f053a09d458943f1802a06e4386870b074e0e8469d8ce50b9616942c4434f9a5a32f40af8c6b07e2340424288430f6e42c41a743f1802a31ac0328cbd05560c1418581e1058a1c343858bf70ba60fc4014855f122216221f8c1e11a5a001c65e870d1a76085437e9157117e20dc672434f800e322c1d383a11a2e34ec672928f11da2ffc8498d4486970054120823d012e42221a4c0150662088c131884f27a605e4abf8677004e5324a5f433f860e0be414e42038bee171c82b85f2834300543b281c4804b005435e925a80473f046ef83f31ef50076346935e802b0cfc00a81a511460d241a78943003a25440d093571265007600a8349069e4d5c01280f3002a0694384894302e615c42c18349126613cc45388311fee00741f88517202e252434e8753124a061c33591071f320fcc6f9401d804a03cc00a81a5126613cc45388311fee20bc40a8ff3128612d438488a30a4a05c40b9801d0046134c29c8937125a036422384932506033c48788f505d20bc49b492e5245a04b44a4832704060464427826305aa063467392ac840724cc4a1820306962404573866f1c4210a471b41a1865e009407984b5107624b200ac203084e1c1c01281ad02ea237400a9017033e068484188f492cb1d4441549618ea208ca4aac3350e7d254e25a937a927b148c2a44921874a3e92483cfd10c9e3f22472c00718fa31c422f8c8891c7218c38a457f861e15fa464c52307f9230e19690da917314842a248b581761092446d23b0f560382324c5250a8915fe003823c8af319246e542038afe15e431f8203004a005444681ac914f13142a484b50a4a22d2101c57f0af2080c31f473d800e0c3c17e823c840700943848203087e1cf428b4203867e229c1018920914f0d2c1a483d10af215c41a58349178e0f3a452c0cf1c45227621f8fc69137151444ac7f91069224e1929066911b05d4446451782e6145c80b489187b64b52447c007249d22363849052910b19bc80a47cda94a4c1c235473182362c2a37cc327031917f628a90c08b0f1a3419082a08a37098416482b088cb144423e43f18e0e05cc28c901687df3e141f98de687c30b840e582a2869b4bdc8378792867f080c490833f1185062e4188ff7211d010634991f4802b062c4a180411292146400a888c8317062c012893d0082252428a89250a322234288893309e20d3449b851f088e150c41883ef0e8225441f0938687df13c4012893d031601044a48515124a147c2a1882f0a2224cc2238519111a05bc69587d507c30f6c496434d8316009449e84f10d621ae44a8937b121d062e012893d00822524288893309e2134c1a5834f096a129c4a189372996129435c88a3025a1d8c4874041804a24f41a4834f069a062c1f08937094e01021f0c025127a0d340c583e11286249430a857f0ae21c3c31283490d62) (ReplayFast.packedGroup 6 0xe2400a820b02c606e4386870b03aa16ac14741d582d20ae42c9820b0596070c18881d5097e16642dd9167108a212c88191851dfe09140ac8c54848b09dc8d58c6702b62f2a0eac00706160bf40b4829f062215fc54f41c382c60c4410582b902d2001c63e8cb10b260d3c67682cb22ce211c85890f9188a45d42b881c282c70c4410582b902c6333c8cd800718fa164c67682cb04b9058e188820b057205a40b1834f06b6164c16581d5195233042dd9167108e211442590b12206461487c8eff235630e462b815b175d075616581d5195616ec2c98bc922ce09145d58845186a056c88186fe85971c2c270870909ce10a20eac70b09c21c2427386dd258207542c18bc9059633f22c1c593176609768b38847216203820eac1d504b90b2e374885a84bb497c16541d5a4be4b0436e85930e161c1c85c916704e2211c83281d508ae059462686a50b5209721adc00709d6138426c84e718e231cc2dd800718da1b745e4824517460594618434fa336082a188c20b05720c4415c820b069e466c2ec8ced184a3daa1a7c3b3074e466c5d98ce911da5342188d19b18b9082e15c85d902d2058c003830f06220bf4185835b0432160c1a785df0c22172c3b28ba317762f2c1d68baf0b5e45d41058789053a1af45cd4765800e0c3c18882fd06160ecc1d88c7d1a4e333c2d7917504161e2414e8c450d7b090c13a8a468c2332c41d98baa8bbf2e9c1d98c988b97001c18582fd0cca0a7c2ec8219060a172c5d18bbb04ee0e9c5d98eef058a2e7c1558a5e8b97001c1d983ab18fa33b401792810f563bbc323856118bd160e15c85d902d2001c1ad821914e1122e2de91b8884f138438484e709150d6e15c816902c60d6c02283050616057c16280070bb2085427084e70b06109c2528071011d109e1858045060a0b1438584d90e12139c369856b084d0d6e0b483050616058c0af82c506b6160e270870909ce1ba4245cbf709150d6e0b4830506160ae40af82c5000e176410a82fd09b21c1c273829f08f60d6c5368c0b1976328c1558c6686b70ae462e8dcd0eae0d6a2bcc6e90c5e456c23e4571996209dc69344bf99fa09dc6554427a2de46fa15dcaa90c2a2a8215cc2b9084e1c1c385816302d215e42b880070e1a0c3c17e85df097e0aec2d285a1047a139c26c847b000e1c1c2e585830c2231f46448c71075e302a2c1c4e709b211ec3838cbb0b06302a308ca4b148e09dc66e83af1a4d172e0038bab17464f045e542bb8e161c3425f82bb0af617ca15dc0150e161c3425f916b24aa16242e5861105760c3c18285cb04aa1c2c38684bf14891846187830522d60954383870b0af215c4003870915e207a465c8c871a4a35249608cda897f0054a8f84be8bbf1c1c93681628b0732c465483af175515e600a80070e1a1c2c17e830b053e54ec37a85790b12172c10985f68af315ecab345178e1a1c1c2d08624884f0ae40b48163060a0c2c0af81650a2e00fc8ca82c5084d15c637a904c8a2f001c185816905fa0a740b1870d061e13ac26c87070e12139c11d85790a2e15c46a5847d0b06168c2cc8a9f154a0d4c6678cdd08c630e22ccc0070b31160e383870d0af2160a2ccc59918da322413c8c308b071c1c385800706160bf414e84e709b211f4352858311ca166454f8aa906a6185466b4599a22609dc13d8c348b070054386870b11ce25622bcc5a10c4d15c626c84e709c213ac84f830f05fa001c11d830b02d20a740b187070e12145c6a58acd1542273c23e94ed1591145e21284230b4a01148df8559145a11fa25fc5e323cd109e37783f0857305a40b1800705fa0c2c6598427097e53a410a806f0a2e15c414e8015000e32046238039061e0bf418584e702be022463080fb1a3603bc01382b90476070454f87af0f0e3424086855909662a9a15cc0911a36311c0038c81035e025c60f805f248a334c42c82b88ae305942134517884e001c6408579196512fe2138007190232cc28b8cd3097e15c42bc8a628ae315c42134517800e32cc17e830b0b0655d428b4583800e320413b82751a6e45d462344bf897e2f0c67844bf884e001c6408cb30ae212fc2bcc2750fd515c600382fd0616509a25fc70b060a1c24185851723363bbc2e982c50d961ba468d8cd309b2139c69b847b08be2992213c007190232cc17e830b177e087401784bf053e34dc13b928114c61eac32384270a2e466c2bc45178576291a213cbbf1936109c92e8cf0897f12fc0038bbf043a33c43dc805d118a145c00a8007190200bc386870b0baa16242d485991a61145e187830519361ba493985cd14a912fe5df919b084f326c0038c81005e32cc38583050e120c2c77785d318c20b1415586cb0daa1ba49618d36871316bc147435b8c9e19446928d3f075a23b466d416982c630140b4434f976e0ecc68242b989b2139c8bb416982d20ae46848ba105761c3438385ab0c4d0aee003830f05fa08ec0f3857e857305a468482b9191a331c00380ed05762edc1d8800701da00f43868707171e20b41f587b10c4a1f842d48d1320f6341215dc2bb0e1a0c143838e19069e15cc9c48625256a0fac6328b8e8577001c18784eb05fa136438382ba869f0d3c3088015007e0c2c27380972a2d0d3e03586108577107c9dc42b982d20d6c686416982d2058a0f4caf515dd05a638387090df6))) (q (ReplayFast.packedGroup 6 0x52f25d3c2ff2059078e03081e291ef171c47b48898b521804161401380262222471c01311c525460098950918b004c46248c78026231a0dcc0130371237600988dc8693004c1a4434b80260d2a012c013004906160098184802b004c00a48438026210a3f5c0130fd51f7e00987de9747004c8d247b980261ee25d0c013246d1ed600987b48f13004c3c4478780261e1a353c0130d4d1d9600987649273004c49c472d80261cb237fc0130dfd1b0e00986c28b33004c2cc45898026162249fc013127d15fe009857e89d7004c27544d9802613625cfc013279512fe00984be8853004c214439980260e621c4c013071120de00988368623004c18842cb80260b2a161c0130585009e00980269737118c550c03915412e46299907c90c7218c4134b8f86421a8a5c6c4f50ec52e2e18184e30e7d2dd67c28fcf076236a25a5c4f70a95008619c802096530cdc0db4b13839e46f257ad027009a1202578cb89183a2832577c5150e512b9e03780430b62223a566c0ef00be1d52562c27117492aa61008bf4954f1c5c47c49cf84d24d3a432c07d139d102e20588648b3b167401791ab04ee4aaa552c1ff17b92a860778ac482fb137c26e90ed02fa51ca54fc55f294d2a3e0b985390892481c8954a8d80521bf2545c437289d2a162888a8495130c9caa84a858b4616843904a83875e47fa536c5210a3e2a32531c2e30b0d1a9638586a493030cac4c04a5f82ea507252ac03b1505242e1d4890a9227001c4894a4b800e46824e7c00724a1239e28389ce80b7016c94541bd837a239a4cfc511133d291e28392e8948b1454ac448698b4621a2187c301061d211e00392608813102442349458c36491a209c3c322c9061e0c3841301811cde39b86ca927f1c1ca0547878e0e1e1a49cc5d5267d1e263c4823292530c5c80348f58e12503a478c30928710a962d082a48b330b5c2cc48d98b4250b2141c007050523061718b4a8b970c949d2430f861e172a444c22b12a1160608d86f88af71d0415b4573a5ea4364ac341e78d160c9c08d90eb23de12040f386f88377505c813804083731d0c47a41b78e0e511200dc0ab27d5004e47888d9036e004c4a281b92a960c8c44482bf0a0a20c400d89390a9624a20dcc60d002625142c08573037206ec0db86251182291411d82f5064609544448631057e214c32985d929d2085c172808d0af624fa522c0a501724fac444491d86720c4a2bdc5dd1239004e009870711b20c942bd8ab1205515ee2bd833711e115ee2bd88d9064a004c0dd8707037a2ac4189833911e126960b3847c913f0c5c60e40138356004a010c5350e7d004e0098021134a236444f80bc934b06ec0db89a511b126c633289b0853f0a7c5f3829c945b416cac24981826a26024e7c5330ab526ee27b8546936303f4ac9494d9c8a3b1413d8e908df3146437c489f8c460c94aa5457b913e26c44a6401b8b0215ec0dc801b004206a447880d928d2095c19c863e9363037c49449ab886e156a4d2c3250475267e3458ffa903b09d440e90f893371d4483349978d3249924c9d5651ac603a46de498f815627622b8c2590ae2094a468c95d2a3a23444c6c90b1b11262612c946b0d85261e00b800d0179261609a82c9065640124c0c4ab197d25f6131933292f30804a1449758242564a4b7c26305aa0a821a6c34d183925b62938383086908ae115927c821f1464087818c92cf168c83649598a3e228a4a8c6c10d760b0a4a4c6232471250e291893789e6218c8474933894e111c2a290b508d524b63069482924b072c111860d0f3524462a4889507e9243e3ca8ff7256e403c38949038e862406190872491eb14d428588c50e7d1f3627f81070f99239e2e386610585239629a864491c7022c043802689b71c9426d902b0afd234e46f86f3259d158e2c8805b224a158c46948dd8aea15ac26c48c7864a51fc39190670c320b0a462c5cd20ce17fc16548bf8b8a44da453c077072d20e641c82e91841228e279854690f74adc43d8c3e8d4b0c2c38382fd000e0a74352486f8cb21ba436748678df617da430c6cf23aa1b2242dc04b257e0dfc42cc5af0e51211e300809b07d1005600a94e290870054abd482d802a4b1a3f5c0152a5d1f8e00a93ee8fbf005483847bd802a4e6a3dcc01516511ed600a94c28f130054a804787802a53ca353c0150d4d1d9600a922e8e5b005492d46ff802a52c2361c015274d1af600a88668c2300549cc45df802a48922e5c0152761166600a94188b1300543614583802a31ba2bfc015183515c600a93aa89d700546a044d9802a472225fc015210d10a600a937c873300549854389802a21821adc01522590d3e00a91208623005439642cb802a4392161c0150b11009e00a8026857342742ba83e8851f0164077877510c909760388f00848b164c85e90f884172f6c95741d589ee148c47141c3808e4a220b4c44709fa4cd20b1c04506f1056e105919b002a070c0b18311041606e415c8169000e1c34275870b09c2136427382cb03aa31cc2dd824504ba17542c488370b1616648b3884522063bfc9d78c5102b62e8a12ec0150416070c0ea84e709d6001c27084d918e609140b48163062206e4386870b05fa0c2c2ea8589106e16ac14f8b13094a0e648de8a9e848b001c243848d058631420eac0150416058c0dc870d0e16) (q (ReplayFast.packedGroup 6 0x22ce1fb880f0a46251c19390eb0c1a079c491860986820d1427a89108973225487843f7901e251c4a083f5101e22cc30484b9023644ac37c80a507ee248c1b2891e87ef148c1fb46098c1222ce4a088b1895e24d21fbc341068a13d41fb88a1912a1522304c8b1034a44ac1b6851302364f0c4508609025a052c0a0814d004e22cc4bd8b8d123122ce224811b0a2605cc384853909de026c37c8977171a245a458d12b27b216bc08d88b3097226d445889b6916744ac9ec85af0236257c4b188b18df21604aa44609929e44ac1b6851302364f0c9ec85af089205cc3848539219a4bec4a883930c0a0f9c30491b1214603ec17f825911e5203e0d288a10a4a1c0427b8171068a0d1c40748af896a22ca44dc89b134e12d44c8489b895e129c4cc4897915e129c456480f8faa20bc44d4649809e45d498e8a8887eb0fd4628888b034a2284197889688d34afc54443f598a222c42798931116213d4491880f11160fd42348649128e253c2c0c707151e1602458c88b068e0d140d288a102e2149491682f1112f20ec49541278a32112434c812708fd203e23489348c9319241da89a3112e0694457464998a21924628894109ee203c4138875100e226e5a5892a901f203c38084f70a721c240b98347068a23fc4988449024e49c449580a50a42152c916889b10620bb44918ff7278a4382407cbef101e21c497282ed17d62046290892a87eb11a41fa86b112691cee35889a88def14844c143f588d2222c1fa89b9076a26cc324c897034a22ea1fac6f707ea19244bd823311dd192619382b7076a24c432484f31275192635890130cca0d1c1a08327056e24c4233880d10624af41da89a30c9222ba37bc741129d0fd619383b506820d1437b8741136613d440889a121d6183439d83f4902313d41a08347068a1cec1fa860d1512199423390b509891cee3fb873a8def0fac1938519076a4cf480982b70c1a199437b8bd710224af435888af13461494626481187d62f5c1a08347068a26842338c151021225e29289ba8a8b0cec82444d18a4210ba234c469076a225c1a383432062416441984c488d30ed449d88db1246236c28f846909ea134408d8c4b06820d1c1a28545199a332491544d189ea0d041a2890d0df111a645b84690a3e314c3808347068a06942a288a1105e05c43ea446988d222dc62983b512e20ed40d288eb022a22c447481710a56144c26848eb876a1c041a08347068a069445881710a562ffa474c3b5014a063419188e888d322dc08c811b076a11a44ca8c2d121111a608d80fd18a6147c4dd8c4f0a3e0d041a38468916f0ed41a0834712ee26bc28f84f5116e03f408d8469133922de1da89af18aa23ac191818d0a2606944ce898b116d31561da89af09ea147c1a083451219314e1da84f70a0225c25ebc3b512d2265427d897092d313cc27a896889a30ed44ca84d11211236e46d8c510a3e2f5c4dd894697af0694450498b89e605c428f8bd705e215144c5882e97af13cc5eb49bb82e20d141a3870109ee1d7441889ba98a30ed449d4c2d89fa30b2268c70106820d1c1a284fd0ce6134246dc3b512763144498873111b53146279851f06820d1c2a18831101a119c3328e0111b5313e0d288ac97af147c5eb4a2d89ee28b44134c4d86820d1c1a28ce319be48b244dc341068a13d444d4c4b864e146442d86f9009e2e641bf85ab15112fc61e58fa697af0d1c1a2922c921b029444dc89b07ed1fbe1a38343206241844ac43b597e2312c4a78c4f126a2f5c48f83b5096225043598c4c876b313c49a852b1896253c5eb891f06860d1449580cf236610bc48688030d661fbc1da894097df0d041a38bee989f312c4a781a9189e2282603c34706860d1460380cf0a5e0bc43f94c4f8d8a31364868c471255312e49580df17e131261f182c2988f0cac60349b19fee1e5495b89b11e090ed61a083430bba0ed2622c4bf004e0dcc23e4c418d32380261ec04b200130e60ad84ee986b45c41cb856b001a0dea619c37b148d30c62e982a6985b0d041a3908f0ce64442603c0cf180d30ae1bb951b0b5e1c82614c30305f606e2612c43d0129307e19c81b898370db49c24c118cde1f32605c79527652f0e1b28bc30cca4e5cad1860d172643b25fec52d06860d1431a842c97af2f5c5f8c1a911412f5e0b88bf1181610dc5eb8923125614bc06788f3180e0ce417881b917fa0c9c4454bd797ae253a605cbf117ae02544a74c0786860d142978fff25053016ab1937297fb0d041a383450a0602ac5ff4bd78a620d0c1a28bfd125610bc40487a917ad2ffe94683f693173fcc941898a97fb033c4954bf197e2251a4d5c50913552fc65ff870102e20d1c1a1834512562fc42828bfc97ff14bc4954bfd819e1fce96587f297f718545e84bf78a6a1d142ad4bf3865604d463d4bf18356222a5f5c4fd17d52fbe33584fd08cd2fae1a08347068a1c0433584d1a5c213425f1c53b25f52f762e9825c97b751348ac41a38d86068a05fc231017d2f6606781930f3e4bd25eacbb317a7417c44f4bcf8a0224f25e5c345068e1d725e3c31b18412f0e28793cf1e0a03f443a943323112efe30b82c29777142c3944bb9aaaa510246cc5e303961e6c46c8c63044e1a041614bb7881a546a5d9c4f512792ec69738c3e975f49343499298975b38043a74bab809a) (ReplayFast.packedGroup 6 0x2aea49dc325056d22ce1da834d16922b9449d8a2b16aa033c3eb8b6f0a6a1d0c60f9353062a0c9c31888b313e924ee0d483b492631c8c2bf445b928a0b0a1dac3b516d102ce0598026876b24c41da834d13ea4ddc27c8549157620c4192879508b62d2411986231c021d44875868d16be5294584445b876a27d41a6845b16a924d628c81190d1a0b8cac695470df124c655d83b513ea13e4572834d064a29e468f8b550a96116c4188b490f2a188c7009241205210a405289191611116e27c854b105e20c43ca87f708b5248e077892288b7148427c816f0156307444f93d526fe43c41ed82ef161218343ea948308b62d7a465c1cb23d119f648f8339064e05cc38394570e8224c4809933d0cfa1a2446585df0d660a2c13795530df124c619387410ec9247e3a086af118d0ed61a681a5145614945728a79157625245a48d19105e3fcc837891f06560ed2495c741118d248e09d800ba0c6002a48fd28316a90b5e16b826323e24552484c6a90e590ed659383b516a91cee30f861905850d365b6834d157516662ea86d2869b2b942cc834d035229e45158b6b035627d46f88b490e7621f43d0890916de054c98d8b2692132d5429780cf28ba064c593812d029e0b640128ce705ee40f239dcff7206a407c18e8b08869b06a45158a79035627d41a68b6f01be2d521a6c31b0d661d145aa8b27004214bc067945d0c6218ec1a687a10afe2d243ca8621039e2ec22ccc5990e7606b2330d1f10cc251b239dcabb15ca16645b48a2b09ee149453c85490e7620c41728ff712122d2430a8d6f0e220c64332908d161123ce98f905f179d1666572873b0b3223ca48cc3170305245e4c3912e922b0dcc240491196aa06a406f8a2a921b0c6c28288ff8c2a4eec8fc4861935a44ca411c7610ad11cee3a988ff15762da427b873b1456149448685488e772dac0d289f50e762c2480f8875100e208a39dc861044613dc18e812112222dbc9bb8549105e20c443c8ff725be3c1439d8b2692230cdc0ba92eb018a47549fd479f8a961e7ca2e490d90623fdc0d68909a7ce1cc4484459995762da427b81a513ea16641718b55161214842a594ed178e20c45af860d0f2a3fdc61f92b71e0a029407e86652a1d16660d289f502ea2da427b890d0e9e2dbc9bb854910621e547fb92b71e0a03f433285991612423c5af91ef151a2cea2ccc4f70a9220bc43c859925be2c9a486c1a513ea2da427b8b550a42152c5e388310c1a1e547fb9241187e4adc78280a501fa19944868b09211e543c5af490da7ba15fa484cb09211e2d7a47fcb69169218544798a2b0a4a20e40678b5491e72d246f888f2904713dc2a58b5484430884411486196d62d7ca38886091e706944fa426b8e1609aa477c7550f5523ae18e824088ab11548df40af815e2b3243dc0af10f51d6e057875a91d302bca60400b815e002a3aac0af0ea9208e05788228ad302bc2b4483f815e20fa3b0c0af0ec11d66057875891b70db424048c599ce057c10d48bb8ca234e2372c5dd0dc922ce297834c916314bc067834c915b142421b8bf691370f3c2e9929e912f3f04a8d8f7a911715647c6446786a2119a430c89925c5204605294968fdf4bac4304607a7ca181ca51826e8dc30c646b74469864a06e222ac01108a90a7e18e81cb04c60a7a15fc1cb057d0ed6111814f192a18c406392f6868b08cc0fd8e0086874b9482d9344821f098c16986e0815f02bc62884691162043a057c89b076a1514063892b18a202bc1a183450ffd1bde2e9888a821f043c4a04469876a226c19d80af18a213e41a183450dee151c417892b08d224d445b90488def2044628434788c63c12087c897129e1ac40878c51126224d425387ee821f1ac40878347128e0054491434798a21bdc0578c5109f205bc1a38345115a1f5417788b310621e5460e48b7818e1ffa459cd1918a122b60578c5109f24172087c6b118a21bdc0578701021e314237bc51f0ded043e27c816f021d22a629c84490a221c1c39090670d2a0bd417d895127161cfa44dc897129d0ed6057817b076a06b244bcc510a4602bc27c8347068a4e1caad488ba0fa435c03b8c08901f1ad435582c28e7719944b746498c3a185c2c444eb85b2495a234c527068e0d0c40a849087ef1c2439f8b8b05ea24fc27783f58c02419a140c26105920a021a0c3250d822544214861f03b24b320f3c61f0e5102be628888b03ce02bc2798930815f02bc0d285230e060d1c1a28549105e41bc3ea8bfd02e222a2057c94f07ea203c0f383f70c9202bc44d8741257a225c359834108d2311c48a446982e213cc60343419306129c4bf40af815e11a435881a5115a05c429283410c3a185c4a84469a67a1d0439d4341876a0d044b4843f198a043e2a48bcb106102be1938c4b08d20da41dd84eb267a1d0444d8539072602bc1f28407021e009a057c5190e0e05cc21184ef08a202ba275c4691896101445987410e2e226c29c839109d522ce6258617030a404a324c3271166226c3a0864918961d9635787648c930d041a18f7888d30c9c3248cd908d21be2459c6b10e7502d60ac86f8815f02bc05a8026915f1cd446248ad915e22b239dc941096a24c2304c5a30b422a221fbc9b9133a12d4253873b1369079e40783f71166251c19390eb0c1a15ec34581e7034a4f644bd8a3f0c11)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20dc4b5853891e7051c29d8c31094900a62a0844111e62e143588fc7028e2f8c35a8029054e4fd40f448f380fe150422088f3175a13145f788310f2a2e3456f8ad7113e276a5d6c07f0a8211044798bef09652e3648e823289672b742598ae291e715045048bb10d621d3c5c685230a923f1c41884b30f2a3fdc4798b6513e62eb43068bc69653088c5944bef828e14ec0ba8223066e41240db8bef0d7237bc2524bef8d6a0a9a5f5cf6f008a37425ebcb4d015627e25e7c89f2b06041c5a34bcb96a22c4444f89fc91e72d1c5b288f313e52eb65838b6513e630fc4948bac97632ce44f68b0129da2d025c6cb6716222e344fe4bad81da0294aa14b8da9da2dea5c5c36d07a52e1e022910c805300a47e783ad07663e145ee8da8970b1ac43a78127864a049a5c0c54100fe06b25b4c545289a1b2a51ac2f5249525ce0bb8972923b1ac43748bac8eeb0bd411d41e7864a1a240f34539a32e3d640b3816b1cea367c077802d0eea020a25cc4b90162009a1fbcf3305563d620c6c70904462472092c56b0ade15b413790fa815b1494a4e407f80fe1ac405640b5819e2be2059cfc71f0a39ec7e7884d1b5102b603f85390e120c8c0b9818d0a32069405980b508920494398912b02364f6436286bb0d8222bc27784a5146a0efc1de83bb0df222241fb8393015a1ce406c90831dc245445b480e7164d2da66fb8e031ac6447c7124b279b4236943258da2935b09b49a740b5831a26b403f8b69016a2c9a5b5c21705cd02d60b987090a3227d405680b907d2150421f832310b625448eb8609079e5252059c14b028202cc05a4b69831a26b44fa807f0a822c9c05680b9087e0fa40b987090a721464277844f0d82254439d86091f8219447df4b2793ea1aec36089510e762a242d88b2696bf367c5aac0e91bbd26b60c6807f0a3226b40a5801724c6046429c83230d761b04457873b0fd64cf411387390c1654fc272816d094a238c96c4b498676027c1f486c526924f92593c6bb0d821cec11f49f58c324a6c544497f8c0a53d244ec6bb0d821cec3f589f527c9063603f85390646227428981250e6244ac08d93d9146a0dac0c680ad12d24bec8ae83931359227603f8539113a1b140d2897e910f221c39f497f8a821d4c4bf89a9164e02e458593e702ca18bc53c8df301d236e2593c0cf0a4a15043a98b85087e152c716882f178a3fcc837873f28ba18c497b8b20913b15043a9889d01722c2c0b295ba913b150444e4ae59b5203740738e2c959b36b4547c0e71c6129e651f8b0d16ee19cc5b14a3fa2d22c3c3358b06946b28d489549ad8646046493189ac9477182c1614a35a61a4f624fac30723bd26ee310861b058512e625c802693731b1c35f8c00936f1a3470049b5872217941e741e98c8a07a47eb46f18dd21bc41504287800e0a1a4d7d34115b526862f085e70585068e19b81a2824f049c8754999857213ba4cac54b16b925ee6d48e2d01c6379a4bbd38d12891a9622487b9101e1a6e1b8959a89730d6c63a41278c3e1864407407f89724f9c03f869b09ee13d44bb812717111a6e25c93e700fe498c08c86a50892144c09292710d3602b4471896927262a02352c1a500fe28cc2928549105e3fcc4da84b900fe069451985250a9220bc7f98aed10623fdc5b38b790d4a2dec97282e925062d72352c1730e0e213c4d7407f897206949f3807f09ee13d43529545024e228606f8b808d4b13d427b897b024e28e203fc4b924c604640d293e70d4a1124289812527b2514c938869b0d0e02b4471802712d24e4c1c9816d05aa4dac03f80c7223a284a352c4b90d4a34bc9f38d33105e2ecc5a246a5927a20bc43c81a502320c8c0b99341143e098c16a896f28aa1a944278a1684b7088c80d825b2836265212dc2df0396021412d44b9933212e427a88a10e622d42450c4f316cd12e64cc81a50646268489585130e62046c1a8818d014a12e42928b5116ba228487844b9897228ea4d0c9991342069451993670a9220bc7f989b596ba517435c8b2e934306942a08a330a4a2de45888b67268a20bc4188ff31fee423c5768b7b134226be597945d16b925a60a58968934752e443549999332268c4d787311367558427a8990935f0c8c4d784f709e655145b280b90c4640a457149af9332268c1978cad1a5e26a24d6c18d016702b405949a996b212d45a949a3834a0c8c4d1912b0a261cc408d8351144a063427a893d014a20c43fb90f1144d268e0d28a1b0a8228a44bf84f312864dec5188a1f142e2686191817304460cc4135875120264cf430f86a2933b1d4444e499993322684398811b27b2267c33294c50a4634bc2a48b05133a2d6a4d0c9a31341269e1978cac934713dc279954516ca252457149a1aac226660d28a1b13321cc408d93d9144a267c33284f5127a28c44cec83106324c0a4ccc1a5145213cc49e882f10f2266419686b9143d26669828a2692ef13cc4bb4995815a009a4c8c0df1689262e5a78b47211e2c0a25cca3d0972152a4c1c223047525fe51484b5145d25ee27984f5146925de27a8b8692e311242878c8492d30504013496386b60c4a4afc2c90dc5253e03b8026928f0c5ca064941867e4bfc151467d8a3219f2488cddf01ca388a459c43706ca0f42373c4b70cde1b9a1dac3b5116624445b748b391660ed41a687430466) (ReplayFast.packedGroup 6 0x17fc475427f96ce27f45bc889916f509ce13f8273005109fe2a0802904fe1ac432289450ffd09fe01486ab03ee09fc35a886084ff01fc35884f116a227f46f88b7a84e701fc2a08273035907de13f81f68fbf14ec0a381a283ef15043a880290e9e1a3438381f7170214ec19b93d305c6051c9e881a284ff1ac40fb85410ea601fc014827f044615040d68545127a4f32259d531135212cc2a546f181ba12e2278ca090a461524259c82f10621e543fb8ae115c6276c2418ade868314444cb428995c2033c50b41f78a8200a40fb87510ea60a24700869702a90a262a081f700fe00a421f82890a8201fc0148751035a15143a9875111e61aec36084d506821cec11387ea83ef00a403f854124c606b40a3853b063a1aac35884cb05c61d3c4db868d03ee10fc35a86ef0e761bc4824945b0fbd07de014854100fe1ac43a789b705c606b435c84cb028e110c2598ebb09e207dc1fb8a5089e31a3435584f1188524fe18e9010927b186430f8950923b135490048c3824251d244ec3e723ad218639d8c7e8fff0b8c48e880f0d22157c37e47198ba6171c1ea434191e6135427287350d821cec30587ea851306b40a392630a762ac418e91470ea61d449b2854506821aec360873b24b244cc3ef87190d2e2274416828923d11f7e92c955709aa12941c9835b11d50d060b386bb0d821cec9e68307044e20b41a082a510c11bc637482e305fe5554378929d2975055639a81548f9b01fc2a081ad0052143c22481750a7625dc2248121028e42048bc818517c51e262a280c5294649643ef4671866e10fc60793d30a76112422b8753028e41240d188f303ae0db41cf80ed222e3e1231cd3930c6f023496c44f18d6a1cea265c12100820b8c0a38be317ba05b222ec4cb268909fe70086970d0a004a139c3370446498c171814720921b0c08e942f02d9088628a87ea82ab25144a841278a420f6c2174029805201fc57f8221024e055413984f90a9620bc4188ff30f2a227cac180fd28ea2894697945d16a21b145904273937a033c13f8bfd04e6150427a89ef0f1213c213fc27f105e3fcc3ed86b113f909fe2a58b4b09ea27eca7889ee82ab289c4f8852509f24dbc44f9583168a03f4a3a4127805208842248aff00fe05d429d827f0a42049c27c83170a9620bc41888790f2a3fdc44f9583030603f4a3a895b0702174c0aa8bd7203e2d3c383851109de11fc1ec86830ffe031c5b441558d721ac459092df1795049e13f85210a7605d4014822108922bfc03f8541024e2ff4383851109de0f6422e89fd09e227bc27a8549105e21e4837934102aa2792278d46103f608ca22ec17500fe00a457f822104fe049c5fe8707089214ec28884ef07b21484625876b0f1220d468c89ee824f148409389fb09e22d2c18c88311fee1c4c33294611ade27ba13fc17500522bfc110807f13e209fc5ac863716b61c1c224853b0a2213bc19284f90a82256c2e983f50ea211240ba87070a76144427783d9064a27c42a28789168a2d2444f80ab270a1e641a8845c8c6f407c6008875127e2d1213fc9f1024e2d6c6008df1168909ce69780ad13fa0cac31b422195fe01fc2a087cd044209cc27c83170a9620c43ca87c11fee52945e7818316c6029480f8b651c02188c4b086650d8a2c9413082c9295e09fa139c22100fe2bfc3e685210a8227cc4fc8bfd268a12d44198769185a09cc31bc6c513c909ce337895e844301fc57f87cd127a05bc27c83170a9620bc41887951fee560ca528bcf030624bc05386b117fe2e345b287130cd219c413982210d722c92110c703065a230c3e986370c72088249ec07f15fe1f344f984f30a9620bc43c86b90d622794a4f89fc8f9b2d4c4f884f3294a1e54418893d13522d642a3866f09961f3249ec6b1127a2d7257fc02900fe2c144f1852109f2152441788311fe621e48378795188e313458787070a22301c50d945d0fb62bfc3628b10980f112458281750a7613bc1ec8c4b16224d0457f8155a89a05540638c0717c5312e2248545018e3142623cb0500fe278c27c85210a9220c43ca882f1fe62c1c6258b0500fe278c6238b0d11322c3c27c85210a9220bc41887950fee120c58182330a821d44582807f13c6311c5868899161e13e42908549105e20c43ca87f709062c0c2a280c71c02199425a88330ed22034837802914c2023462791a7099e1114628c4d10702256a627c14701fa05b416386e2989b300498f8b029897286ca2e87db15fe1b145c64c47960a01fc4f184f90a42152441788790d6240bc588448389f205bc2908c1d01560f6c9ea82ef090643c2009c72d002530b64b0899c982b0234a75493f8eda227a44cd2e3096a22621fac3f5127d301e1c084d0980351845f3947489e313c429d81751412280c22489770d492ffe11986e91c012ff64f189fb13f227c49a8905b16952fbe5148a1b294a26f25d8c4f709f227ea5d6c4f909e627ca014c07f0a8200a40d646a58d6a1a925c6cb67162252944fe4b8589ca54b24b5cd8501ce382a29cc95f14d507a694c823e805315042208029028e25ac5f184490a724b642e988f30a8a2da482487510ade0cdc6d485ef03d20ecc7e7496b8a8200a4a4a85398882051c0c78175090e3f1c75d87510ea64d942a2832511e61aec36086c50932135439d8def1f361ca49f28067250a)) (q (ReplayFast.packedGroup 6 0x20c457187951fee048461f8f0517a20294332860d2b22294a199cae9034a276c27c81750a821c1c3318aed12ca2b8c25a937b15322b6c700833304c60b5464186970d0a1754416466395d206944ed84f9153200a46038e01188251c4ac2866515c620cc430876901fa315c8a294fd0dbe0b1c52985d90bba072c9cf8adc84df198c1374cc1834a278a303c70902ea49ec1138606997b3e347ef8f0b21723eba65dc3831f3532e64158121127b0c7416f893c98af0c7416a8c56996f33ccaad4cb390622562658c0291531302e27b8bc70a9218344188c0b27ed32bea9484af095a2cfa1fbc3f71d75045e0cd811698af315c91446e58a2a188c3724cab81461a9a112c22518e92f8e27c84f514012b4e2918ad28c73051c31c8be2995303f433283e0994f0c7417181750666098c9f193e509b1136e19d84da861f0c3c12a4c458a1e3112651c2dd02d9328630693d69893108486283711891327e03f8d9e99374aec08d8c96993303143778752992f0ca4189407f80fe31ba649cda12a3a0e9c6c94c8f809e0dea4d2c167240a2692646c5cd05852a2630f86951511317e36694d90ba62f8a1a7c605069d173e2e7909c84d309a4089930893374dcc03d83d0892b12c424a48af8892255a3e0cc6506211b96190958d1335192628a86e50c92555a372c3210d2e124a34dc4b10dc915fe34a869a89271454457822b0b110bce3a094d505e61aa4396822b05850bce2ba857e80270c9c28c86bb0d8222bc009822b044318741104049864e14649a180488323124c8738190843f1f04179821f18bd322e18382670ae1322611486a6981f009c25f8c0e990f0f6c63e4c7f8ea231fa642c1cf0439247e3a0891e98bf0c9462f4c81822204740134c7fa67a4ac48094c4d825a50d2498c74118fe1864498491f923e134c9a9863b12611f4e2248c4c836b111c2558c10836706cc0da87d283af075c0134c7d8a4e4d6a0dcc32103712f9e283847e921f0c6c487435b8396406c1ad8be7067d319e633917098e715647ad4c71864a187c2d1872898df3df47df83af1b4131b6192861f1625319e45385ce931b36344ae898c8b9f173c8cd825698cb0f5c2e483d098c70e441e9487b81de21ea411c173064606321c2c385070e208a630c229004d204e83b881298bf08f4a5a872898bb0ba460e4c59a4362ab2391c7d507b62ada26dc31d0e121d043468c7f0e46186426d4c57863a0cd4131817527ca07642c44c478452311a62ac30705f20a82629d02f160931468178b22989f40bc4f84c4d8a224e3c4544c4b955a527c55b49cf819e273a623c331224530be27a905c985b0dac2404c1b8a464de41fe4ad38a422b4a607c511183523662908d1885c30b8446c493380764772430c51f12650a5643085f6850f0a5414349318e8224c25f8c31d2655245608f891495cf0efc5f84959894e2562205c5a1207d00be017840a840308045734a8b86ca2a2a40ec6dd10390076171801c980f00a41da4c01844632524b3c6eb12cd21965f288648da301cc3684a558b36295226dc74109b520e62928838926713cc4994989866e2622105c3af04150d2618e8348979f2f3c59149dd89f213d44ee4bfd8a4214945134bcf85022c12029c36d00a501361f394a08093077c02680490df1158e1d88562979725a403b84a484e709cc4ab49a9818626a4abf4b83863635ba5c0d26311c52dd6022837e92c7542c4b14b699d1e342c11e4b49881e16d257fc6511fa92ac68ad938494a30cbc50cc4f51949278657d80cf1431273e29092f6819b03340648760936f09dcadb471d8e3a186496b49af8186042c4d4c60d185d255e3848956933b13d42798b8288cb112423249978b4252ca436c3d507a21694436497b889e105a4bbd3f72b3525866d080e71c491e06262878101d5257e22786ca92b701b403892fa9283089c35f82c2927b072c4a0492187a20f5402585eb06fd05460a889ce920f15e423f48999132117c23081651cf122667c1816508c6399a430c6b50abe17ca3ffc0452ad51f3626984df08491ece2b5921e8f1313a413946bdaa160c4a338c2232892023c021943089e3241c32686511f95132e27b84f913c112ce0bb87b286b7072c9d4901a868f0d1c6b580e91b810d1e07380e51ab509fe220897a848309042d6823a84e7139c6f7831283ef0c6418b89fa8167227c4f8407f87660eb46c5402981661f3403f8541035a07dc01480b31056150429d84cb028e19c497d863914a502de33589f8816701fc2a081ad016609fc0148223063a498c3ef81d7016d02ce13f827303ee00a403f84870a8210fc0d6818f24c61f7c0a381d7023a3afc0768e7b01662674a4a839f01160a3c6d440b383ee150421f807f035a051c75f802904fe498c3ef811d03ae0cdc824853b1a2a088c18e93530d7a093c79c82a5047a50bc03285ab016509fe014926303ee12cc119854100fe06b4139831d068e1314696882f10f213c413f89af05aa4884199944d299249641ad44f183ee150403f81ad028e09cc2598233068e3b1c696817500521b1419d91450f123cf430d822724ee3d9c1558b251656279444c8b2c868f28244d4854b10621e547fb8ae3096a27e45bb8347256d12ce2a0807f03ee06b4139802909e212cc4ce47eb96ea36a47c285ef0b922482278c0c50a8a1e2492c9133044e) (q (ReplayFast.packedGroup 6 0x3a141478f0a83a3150458c40578bf20b8c020854100ae074413f8165052f0a8c6a7874f0df909fea038965076a0b8c36a81750a821f2cac08a8d0dfa27a497891cd08823f5c7ec8da91f8e3e942df84a70ebe167475f80ed0336292c12b41d18bf2015c4b282e303a20594151804304fd07462fc805712ca0b8c0e8827f27520a8c08891cd131109fe43d81da83a317e402b82e3023a2fb419b816d29d601e202bc5f905c601043498a490e4e0ed402b84ad094e2b1c04685ed043a074413f405784e217e452487270d261b54020854100ae057c042808d02ca02241cb815b20020a5c3a7919119790a5e349833702ea0a5c84c8313239e08a405d802701f6518c9fb40578bf2292434982e30082150402b827f043a1bd42f695a684ff0cdc0ba8007052e426414d8313191205b202bc2e30a8204740e894eb0e9e28047b38dad1e163a14718805718263e341b4804b04fd1c9e17181470cf6047439348c18a962d4a42ec4a7149d1f2e2a0874e883f110420f45f9949217e4a0386cd0cf7498c3ef4639a7e61a9c0138085272517e60208a490d9a18e42fc467589ba068a32ac11d02da045c14682a284cb4fcc09487de827312d453e4117811605b2020c70706420104131814505aa511c9109155045207d464089d48083010406081390d1a0994a038965076a0c8432a84a70cea4fcc64881211182045c0d19559060e32aa33ac51f2a6215244178879164a43a45614655808219ea0f7cb5121d22c82020c1390d1a0994a03832115de010430b82210caa07ba020d3f31922010408b81a30836254c353465592ca0ed425384ad1672501c4b282e3066e05d404685ed12ba2744088813d246507be19081390d1a2bbc132940703de4fcc64894170082500408b81a30836305c0af949083df1314417881520de0c8409c868d15de09944b283b50a82244422082710d1a501c1908aef263a185c11083eb05c61b543878fc51eb23dec168859b0f96419442e8a550cea39d4556865502b207bc1fb49118a3e02342f693a3070240c4267844715a22b5c216426584ca04e40dd868d12ca0ed448884a70a3e54c42a4882f10f22c948748a949223099433dc0c102721a341718541087e24446ef80d301aa03a46408d9f14c60a8c02187e284cb04e434682e306420cdc110867b15de099464580d301aa1b0c64082a3008653aa4b2c2e30a76051c93181a3023a52b4151482d89e6256422391608eff2ae425a8abe82731b3429d814724c6068c08e813905be1c9e044816c827314ec93181470346047419b90490a821d443bf816b027210fc142c0c1140d04e606a853b090e0c843838337031e05d42a085150e4e1c9430b828508520c4c04e8247105a39ec75f8da91fae3ce40778059251645b409c482d888210344b28c628eff14ec93181470346047419b85410ea220ac1908175193a10fc06095311bce31849758aaf0efe20b44c74aafa6d64edc5574c9d8a76498c0a381a3023a15043a883210a2a1c9c39286170d0a10a4630833726d6173412a4c61860e519c0b64aaf81562aba62bc12d193907be0f782c2931b13e49b842218ad615b4110495d843627440f682c3004e08a4975490b8c2a4cea47dcd8d131a257448588fa822f045c3614c4d8d221ba439680c498833f1c75f848d1f4930be34085de94db135498c47bd866e05d406980d504961ef2451ca091386293c536954f0306417c4514bed860e0be4a474ad796a618d45b34a05a7922814183948e940b31849e44a018a820e7cad349ff8bca17ac16149e7866e05d4062824b0c7a1fba4efc30704ce1cb412a49d5866e05d48e78429054127460f785e50435272e2ea92f892e307bc7fc49658b8e42b44afc95f0949254e1148c74926b3c144fe4129889204a243dc56f0ad61b4a416c9cb13aa254c4e8477f93fe2814500895313cd1d8e18f868d15de187430b880e8cef21ac43a8ff30eda065462692b686870d0c56b44db894e111c0808667070a40c21a1c34302fe136c54c8677063a285c9b38aed0ec62b8c349958f2ad225c456f8d33185d1d8e576832f09ee301c2538cac8cef05fc1a184db1532285c603867709ee0a243b74677826a1acc56d4663823a05b226dc17f21962a641a1893515d50d0e1a1817f09b517f602f887b0301136e5748541035a285c26d84af180e2a6226dc52509ee151c4188ff702320c7c26d82d5264619948838a990c2a4f9c56f44db8a4a13dc2a3882f1fe62a64603921b15b50fb627c84f313bd0d0e0bf8cb1142e0d0c57542ef8f2a0fcc1f6818305de1d721a1c17f076a1504574857325ea2bb44178ff324362b6c1a181ad017f0b54131832102e6046437c91d5053a19dc04c80be868715040d693e715310cce09a876282ff2b5c1998adf09ea05fc57685fd02fe2bb4291833315be13d45748a9900520ed42578543105e20c443c8795034a4cc462e89da82ff0ccc56f81a513b605fc54c84db1be22baa0bfc1a513b60ccc56f80ab09ea2ba454c8c070a3e12bc5f6882f106220d440a87950efe4c7c0bf8aeb01fa315c8a28343018e30240968c9d15c632e4529434381d602049df8a52866706944ed84f906660d0c57685fd9532329cabc8ca486870ccc17181a513b613e42fe8aeb1532301c28f8cb6866706944ed833315d60c6c57484f91532301c28f95850686) (ReplayFast.packedGroup 6 0xc844e6831f06660e5e3588abe866752943ca8831096a11746084321939a0ed44ac88310f2a529418f42658cde0992147cab909e627341478523063e4dbca52431f80262a72147c013051e1e5441884f313290a460098aaa851f5294555428393fa43a44f2427f8c6a306a132c2c929f905a65bd8b6f094e05a2122d2c5054506ce6258ac2802709c41a1801304c9065e1958b20823321ac43a8ff30eda04620cacb6d16ee074c5964119832a3fcc3808171032e06cc2fe402f96da04d4596401d957e2ab40e98aba8027004c017801d048a33eca29827f023220ba13fc52503b72b0427b8548803b004c0908a4903b600740178282803b0c7c16f801d000e48a20e9c4af03a5076e52482df005e14940ed82630522339c1a6812d157e2f6455b41db805e09fc0ed41239582273498f8ab4805f004c52482df19de1a640908c55048a49c417f9483105600bc4708c0c82333fcc190401d85be0c7c1318b570082511c0918026802709941228541005e004c00e9537021e1ac41da811903a30ccc556411986721c241718119063e05cc13188dd12de5154617401d85c6046428c94570df21a3400e85872b1a315417f82670b5a10240e887632a8215c20e8c53f11e1043e56180bf81be2ada009c77f0026043c2928245017e0e5c2a388311fee20bc40a8ff314920ed40e882df051e2ae205fc3b503a62ab432480be8027043c362852500260e5c2a3882f10623fcc7fb81d08027043c3628245002655140ed410f8efe043a1cbc4f709e62b521c5c26319cd043e5248ac31572043c279956c86df4fe4592429186620a4219fc63308690c8662c8aba861f0c6c3ca8ff72842060216bc6c503b50a5e5618d2f156d0a460f58882851f098c62b8ce685072b0427b81da84ff13dc27c89d6816f02dc4f94265805e2852122c02f2195076e556879f156d074e195813517e6131ca7f40ad819e02b20e8cab7107651741748b25165a4b9459541bd8cca54ca0ddc90f106104e613194470082320208bc05d236a0e2a088d53b0be901060bc8c46805f0cdc017804105c61acc021811101a6035464082a318aa045c6a786fd0d5e1cd44bc8254822f0104171802f03b6044602186b305c60cdc604814302b231549e481d300a7242412c40438d023132020c1a5005e014c953816b0e1215049f880d30222320419080410086023404484410cf618e43f187bd076a279c150835f022e12bc2568296822f3f043268fc280870c8406992a7066e272ca3387e313be010c34b82a2822315040178053254e05ac0698c810222051c33d8117011200fc02292d911e619543a4906d0b524fdc21d8753061d04460178053254e034c640816b02224ff404492cf0d4e1b0c31c923120da1b3c62a9404822300bc02992a701a632040b58139259e4b14151833f0cb2044209cc02f00a615040b582630375014e0d2802f00a604e416f8a48830f12b4a8e413983a20a3c0ed8c09027a050c09c8c0902b20c849679477030e06f4a038971085106f60a1813d066e05d4353893904521fba0c3c3210b8e06f44ea413998120c8419b8a050d2e1a14396952480a700bc12292ed048a0b7c01781d101a60354640813927e61b0c0c3827f04ca1124060805311e509fe96786f704fe171c8cc917311b509fe1da8b8b0a8229c425688fb2a3a0dcc21d418785222bd209cc0d501a6320412282df0a8200bc0e88337031e05d43a9944304960a0c0c388d30bee121c0a3839f04fe04e45274187805e09142a094430c7618f416f875302ea0b5c33d8951030e4274220830f97d629c20c3c36f07a60f5ca8c8499087e100c0c3895685af293c2a08753076a129c6d680e911450a5e2538b7c848b150401781d1051e4b3c0ed8c0902b2091414b8753018a1cb4343865f280e31548bc95590d4e0304051429783b630240ac81430a82074414792cf066e05d48369407054631543538753018a471414b8a4b04a50a5e2a08297237e11047e78f851f4a36a45e48fc6852f0f4c1ea929d081e254a122c02f03b630240ac828f03a24b3c19b8efb00f2315432c872d04ad076e06980d5190253aa0e8c263028a0b54a238c0929d6034c64041bb828a4554127875301890446a0286ce80af1cb4187404184c623d2017c1a500ae0b540208541005e05940888297008209c402b82632a2600bc08881bb05aa05148aa86b918f20ed436a944702ca07d40ba86e904021bac0e8808f073e076c42e83b483b73d9c7d78f0b1fbe3a142dd824483a3011404581d119790446131951305aa05940a2915503ea15043a681110546010c962867b0f0904460b2826305aa05148aa81f50a8219648fd8bdb0cf6045c153824f008a1d244b389ea805f015c13182d5028a544ca238041066e05d401786b903760ed4504816d01fa044408e8c8103461b0c11484e105ae0c543e582590c62076c4ac88c083b72824417883110f21e544648181212e2b32017c05704c60b540a2915503ea544c02085410e9a0a3c0b68c790d9247ec090811d0ade51c40ed8f671b5a3b1c7f28f0b005e0e7c8df885e83a312b42ce405794920b7c020854103a20594044867b0d9a0a5c020805703a2292404680890cf61b340428397076a150421d86910d262dd43e58dd11f8e16762538ac6851f051c331867a83a3015c06081d100821f2a13fcdad1d8e)))) (q (q (ReplayFast.packedGroup 6 0x2d941998b7684572dec5b394ed1621070e27c94a529da1e544678b5a83330d0ca528ae2827f04fc13441878022432a0aec9fd028f037c4f8412384c20b240cc40d181a204cc9b440f782f2048a07acb4701a7041c581409d814a246200ac12b02ee03d2008ca99034a03dc147809d002a03040088541087e18ac06986b108921d4c47986bb018a3f54396836b140e0fbc0468a4c81a700542a0843f01ee035414780d3097e004c04e832900220cec1da86f7028e0574045808d11c61a9c9ed826904da31041838753280a4d642088c2d0e59057606a80d3097e0cec384817529d64dcca21836d06d6092c01394fb0e59051e00a862b01aa0a3c06984bf002600442a0814702d6066c620875308222acc2568f591cea3f047e282790575051e06a828f01a612fc2a094eb033631043a986fb030e2aca07bc0110a8215141da8c090dee05649f88015013a004c19480c106761c241478175087e52442568ab3028e0db41b583d50d4e3264114872d01460c4c32e9558813b005406080110a7a1c24147817500261504288843f01ee02740ae836d04560acc06981c30d86066c06293db04d2113413684ef08fe0fa423a85750e6e0ef427842b38a7a08ac2a293f118121bdc35383d50452171c051955907ce0c420aec28f002200542a0843f01ee0574159844911e50ace008828f002a02742a0843f01ee0574159804527c21b0c1bd8b57259d0ace65780150a8210fc6cf80c10a8210fc5aa41c38a7a1c240ba897f09de113422586c306ea1cb20aec0150a8210fc0608011002615149f88c09076a05140b09491293212b48cb409d802a1504008843f051e144404e814701a6035425f846508fa109c9b941478a8a0c84604409d851e004400a8541087e027406980d5097e120434a86830e5a004406288f700260a3c240847509e102761478011002a150421f80f70a8a4fc460481450dee027207bc6b10d161d041da80c50e5e1aa439686f70b562a7c620815d0901027696781c3156500561478011034a004c2a080150d62051c2a240159532004c00a8011051e150437b8329067614f4384817501ee302406980d5097e0edc208875322b645745fc80c521024b3c04e841d089a0acc145915e88231bfc208422b822605640d140159532004437b853d051e005460480d301aa12fc1db86950d061cb411583110b8e107c1b2947307a6109e22688e2883f004429e828f002a302406a80d3097e0edc34a86830e5a08ac1888013018a11d42a08441083e0dcc36193db060e501220fcb852101005600887090a7a05d4147850f002a05149679477028604f409184e517461754225872d0336095a20ed3f721010ede287847f090211341b981a281ef143c0ba8143027a03dc09191cf0626139411484bf0d4e0dcc240886928de525c20e803f22150c860a1815f26e507e60ac811f0226068a0e1c7eb11ee2342091c50f09de0f946224011834a070c19080111406148c2a488310f2a048a008c28f00220ed40e183b7133e047c08987df1531051e0fc841f089214ec0a384a511e601dc06d946107ca025c5fc949683f3112429d8147094a0cdc82488f300ee034c0fc441f889214ec0a384a50ba605d4383822f07c60c44a30959b11e6105ca2882f515dd0c860e181a506410ede29d8147089212940ba87070a22475c1db944d04d223cc03b809f181d0ede29d814702ea112425285110e0e475c2e981a50182317c365847f08f615bc2be811f06f62f741f483bb013e264a190cad3064227620e1c28f00220edc2878013076a14ec0a38449094a107ca26826911e601dc1b2947328c231140e1878722ba0f947f7441f851e00441da853b028e112425283b70a1e05d462f842728c2566c8eb88f325b2481c1ff8992876f0ed428781750a76051c22484a50d4a1c341f191d6864313e40098acf15560a465e98548837b03a41db41b389ee147c2568a8d037a150a09bc00b026d00460d280110a3e273427c854910621e540d98013156a2f5454e41b38522227c5674011834a27340088ac309f22afc0d98ab68023273428f8011155a0a3c0a282690a820b741458a990346137427c850f002615244188795121e2b0454e868b2b0603f48bc428b8a1e003c006811f06e631140b684e5007e022c20f427f8ba6485a0d9c4af04fd0046008851f09f20aa42a4882f10f206ca10ec32d1949004600882a9241907e625f947280232a6414783210552004c2a0843b0e9e0ca422e867f0d1e00440fc84b50a821d3c1548487051e08740d18113089a0a2a10ec5410e9e0cdc1548487051e05d400984dd043a0a2ea3984410b324eda10ec4e109be0ca4287828b08f2326c8e782290c4e22d20fcd35d066e05d40cd8143027a05840af86a7255208a48e793c90f72178c10e4011851e1a3c33f83370a1e05d40098541001e0044006811f06e64aa462281f9239e13942ef862727ee107401f84411342174c5c544b585ca270a22ec28f0026245422e84b5051e143c009854122f211ec0b38d4706ca1104acc443b851e0c84009868b122a117421d84b589ba11340d1443b851e1a2c48a83210a1e004c2a0857f22f211ec0ef816706ca1104076843b1eb212b44f6445d922a066c0b081590d4e254c24091ef1a8e103c07689b71ebe10ee13b89ed095a3f12190c01313910a3e0d28ab9051e) (q (ReplayFast.packedGroup 6 0x7413e85250e6202945a684f51a3220bc418906f0fee2d644e7864d2675034686580d10092065400e894915d10346024899d03b60ed429f882f169a28bc5b1947102e22d6423c883a8093034408b81950092063400e424b8d4e0f7c4538c08831b301c97a88330ed2380433284af064a2914311818d24820c442c48d1f0a71063660392f5106a1fc44188795095e188c57089db01aa13e448c85dd070603a41dc40d593b62b7427c958312320d9407e80a5083901260688117009206540ed83b525ea20c43ca801d064a144419d817504e2063416481bd29b604fc10c822301a906360ed83b525ea20c43ca88330ed21444257801d0b960c9419d853d02ea09c43848219031a092c07c86e30cca1ca4189800f002e007c4b1424b84460c94288833b02ea536c09f80d584d60354a02873b0e520d2ca4d40b381662d1210cc9db062e548a0dec9e5113e2c8208bc519032a0344257827125ea20c43ca801d064a20cc3b48487175a01240ba81170c46380494d9375043206f40c6865d0d4631b44e342199c0219943118515064a29ec43785890dc6536c63885b1058e450495380751906086418382da822f4bd44188795003a20cc3b4824b13e609944f289c7022e276a068c1a5009300740688195219601240ed83b5064e05cc1388a8925ea20c43fb828f144a09f40528a17031a289c19990f101f20d449ab428f83b60ed497a8831105e41bc0e9828f15120c9c1998475164213d4093433384fa05cc111833904d61cb4606428f95be13d40938ae081a3007402481db076a5514ac288330ed220c440684af032a432c13889f501a228a4512828f04ca288c50f8a13011a0b642c48609190903460248195219609c44fa81db076a03440ed83b503a6065413889f52a8a5614417906f10620ccc0938b2114e631b42c4433388ea29d408bcc6d0a750346aa284af03a65614419876910622034417881520de2b7c56d8ae3024e19bc2238397051e0d6456e8a53011a1ed42c486df0dc640c40e785bb01a2045c3288d788093432c0ca8297003a25240148c07161651c407e804915c50a5e398801c84970ccc44f8b4683b700a400e41bd84460c5c56581828377188c52292410b11065600e8195037600a41da818b145a147c5b187310dc22d320ddc195003a00a41da818b145a147c18c84f704e22d8c4fc81bb169a2d645a58831106a1e547fb87f12b06060c08d87150e2603f40528b3f195e1834332838329020d440de4195803a00a41da827116ee12bc2a19585105e20c440a8795032a06945ad89fb0496227c5a7811b16820e0c1ba9031025a133c45b8c08832b00a41da8b770a865614418880d105e41bc5188195052e2d3c5ad812782e2147c06780ad03b60f6c09382f1091e1d7214bcb0b0e6203f44428b64832b00a45188195076a2ddc2a1958510621e54257827113f6092c44f829702362d045ad958515d620bc83780cf12da1516318814f14fd150ea6295370e622ec229fc51f0a9114ee012814e8a33301c00e45138a7a181a15dc2bb174d12d627a937f112a22e224ad45d165d124e1938765087d09f62899408837f0c5c13881bf249a569413e447596b211d4513447985e2321a13ec27d2b0511d6591851b160906660cc89da83872d940e18b0e88bb0d0ca768ae288774fe459044278dc22dda20fcb7b17062d421fac26328a90fbe3628b3a86930b541a440f781ee31121efc4ad197504e616a8138872f129c416430f8a0a0c3a1bac52709290b5e26f82d68577018c15d43218ade2542137c175165103e607c826e844b02c411243138e0e1c7216bc4d707e90aee183866083b7147c5ec41bba6de4c7a08dc3652b06246407e80a5023647bc2d4841c830f0d942a48c0b0375046e8f7947308961a7a068c27704ea2182024c4f30a3e1d9c442401d8022004c0c3801d03b62ad450a8a9d157e13d429280490a9220c43fb8ff726a22b0408d8abb095e034208dc11b0df20294895835121e22ada068c1870092046c0098a9d03b62afc0088a150a4a007455a84f50a9220c47fb935115821be42a09489142a0aec55b4049830e15040ed8013003a004450a852515722a743bf8ab5126e2b0463f804909ea0b5a024c011142a2ae42928013153a076c3bf893715822afc0c380490cde2aec068886085e7037c5a842bb887e44bc45242b396c60d4c59f4297a98a28945818b4d169e1494431428f8cde1e5a0edc01d030e00440098ab5142a2a7427a81710a4a152441788311fee076c56087010632423c3898ab90cca1a84222872283b7004450a801d156a13d454c81870cfa0a5a0e8c51f0a4a28aa084c8d9176628f2081c3270af5007608183b5003a2b040088a150a4a004c54e82b303b620c47fb9351072d040e00e8ac100262a745168abf09ee004450a82b30d66074200ec2b3002228540c3801d0b022ae427982d6803b061c1598011051e0c9c50a801d1532040c52284928207004450a82b3030e0a3c55f83b525ea20c440684af0026012454e8ab909e6111c337846b01a303f437c80a500262a7497a8831101a111c257866f09e611ac081810910661da4292817111ae150455b82bb019e02b4068878105e248b41ef875a85770e7c2ee844116e21b9a159c011021e2852147c2f3153109b601d81af11de308a0c5c18b12b109a617a94de8497) (ReplayFast.packedGroup 6 0x4f60938103009227cc024894313f5049e0818043045601240218a0b141a062c28c41038206007470082330086150437487508213012486541038a32040c02495310a46151c41788790266049c62741038092040c28c40c58bda13aa03cc0df162d012602480c5003a069428c813d02120a5c9f380791461050e0218a252ae643645d9413d803a00444a48109834a010c5128a27021220bc06ac879205d03160218049034a28ca024c011003a012414b93e71616252407e80c5003a150cab040c5803a00a40218b6702d22c42024c9b3009213d40218b508093558402440ad884e2d32024c04902e2146402180ad019e152c178876f105e03141ed8b50818b41bc28f87d5091e1342024c04316b9004628c8049018a0042029c63515c100462a08043028604f40298011025e1d3c0bf81f70a46276c5758543145a2ba42a48bc7105e20c430688790f2a035487481d1036504f64ee813c82870fb4291854910621e540cc413d8a46014c0bf854910621e5410c41398fca2a1a099cb4717aa27ca097c0430a820d12093c18d2949041602189fd2a6a13e49b789188207147c02189fd16ce54d408384a7131903160d2805280f3286c0c58a2880a7285c28c804900a601e4062829709965582062c0790092014c2b980df003a53c457d40798092037cab084f315f1014e0248a5101be2bda024caed00871c24029804900260ce49e980410052088c18e8541020605d429e92eb020a0314171804327a21b0c0d1815907c201e2062c753018a4b3c1c441058092014c0098223063a0ce4081817525d61c2452f81a527a600a44988127020a188c110893f0e5a1b0c15d41058026301c082882f10621e543fb89c7025e2d345ac8bd709064dfc4968b62825f004c60384af14e629d40558483096a24b453b4127863a072c68f873b2379040e2a081030359041628f853f1a3213e44f74041863a0b54020813904c648a4a2381d6820701240098c070a3e00a418e80530e1205cc9f3884f0206150c2a4882f10623fcc3fb81170e0204145128a270c2a35bc1ed937f05da31f4052827d1451041690d8b211646033c30a88388207012400980530e1205cc427833927a6096c9f38c071262040c27a8a25169a074c59041038a7e20bc4188ff320de284c90d8b211656049c59140d18d86089435340498092040c58780d1143604145828521169620bc4188a9d102a1e547fb8c07025e278c5e38c3f1e0a4adc30686130c1e029405480a701fa19940248b05161e23f42a084db2a1e2c1a097c04901a2069450d410580922c0c6f88cc0820701240688a1b00a6040c18f862304de3804920865d020a0b0c68f8a60820b188c192822316260b6a081c04901a2286c0ed8b03161213d400e81a50a3e152414489e3105e20c45868b0502de02ac3ca87f7095e120c4c6937f21e22c1c07e835105de1444222847c81a301240688b0f09ee149447e80530a922a744178831180e3fcc83787951fee2c1405680cf05d2064c41c8d6f0e2604cc097860d0c26183c581923913c630fc95b80a9014e1d843aa8783021a199c2b48385067d034602980d1031e150400e894903590346024852503b62c0c58484f51a3200744178831123e41bc58681271609014e1a18049803a040c068804904e20a2409e8143032a04f406882710092007414481f7180e147c29e85410dc2014c0828411122a308430681f904ca1a9c1db410582860074603813d031603441388049051207dc5d8851f005215045a9892f1696308441788310c26183c83787951fee4c3cac189190e26041407f80a70cd20e140df80c7086a1bdc318864b288632647a841bf98124fc437b81611b06038c7044053803a088c02486b30286301c09e818b01a209c41448bb10a3e0cec2a0843f168e2c842a4841104c220c43ca8ff7261e560c49480fd01da120474781bf0b660b9460a8052832b07dc5d8845d003a301c28f8541032a143c610824b0a91065600e8c070a3e06520a1c01d180e04f40c580d104e2012414481f71762147c29e854113e61b84610854913de183441882651fee1c4c33289150d4e276c0fc83b6827b03441388049003a0a245d8853d16b627ec2a581c310621e54ac1889f01fa2d3c5758411076e24540a1813d051f1b0c25c428986761d043598325123e1aa42894265844a025ca54424b906218343ca890f1232139440841d185ba2b6a081d0cb01a306940ed81d101a201240818271003a1cc42a1824b0a92208c41788311fe63fdc35980f9022e1a8418c93c484972bac0cac6e115bd03460ed804901a20ed45fe81952a6e007419180b90496152441788311fe63fdc1328b65063240cc38a42658092062c359811684970ed4575818b15c50656138953703b607442a488311fee262c41783b50dc23fcc5188b6516b605c423c9282822f548451840d18cfa03743a085410512124c716404981a209940ca828f022e01242a089f9003a13e40148c070c46147c5ac854910621e54ac1891901fa0294a4b84e507ca1074a39837307fe092c59f428f822e0124135c1db076a147c5f189f905222d32132c049022e06ee4fc8b63003a5294603818d8f2a32ca08bc1a501a3045c0ca80d1009227e4517801d09f214941928c070a922ba441788311fe61e5490d8919165606ec5eb4117809206540688327145e))) (q (ReplayFast.packedGroup 6 0x131c13c8180813b0044518801316da14ac5b98437169e2d6c0678aeb013a4bdc07fc5590285027640088090f2a1ea494182e901a230744fd4013802228c45b98013168210dc5a78b5b01fe033c2978b7b15d605cc0a186c525ee2cb440487a928b9004e1cf843d15d628c400989fb15822d6c067852f01be2dec36081730d8a30dc0a18b2d0c761aec4a8945d13761e843d28a7f0f2a1dac80e81cf08662c3c11f84c90139004e008801282eb037c5ad4173802215645b941699f364b2475d4145a1e63f8a0a1c01116e618c431a802116f504f62d08f02826f142c3a3855a82671c2c38682c2825f179c09385ed14a501262858048824f24249aa412380e20e6a08dc5a7041e17ca08ac36525261c5c23d41098e6a01344a8407f993e01fcaa68c6e820b004459e410382062a4c3368a64820719ac3378a6881ff2d6c5a787d7146103ce19881f3215e511a068c1ab003902ce0678122815b10545a440a983d6531a031c011157901263a388c68087004408a4029873e020a00ec01101e5004e0d58b72802302a400984f70021004e02184f90152004600e80130022088c0148109066e018c28c851f0a9220bc43c90e918a1010e054801d00260044111802902120cdc0318049008615044fd89e50dca0cb450c89ee815302b427b870f003a004c008822302120cdc28c851f063a0124021854113fa252c20f8bc70a921834309860f105e20c449f88150f2a3fdc95b8c3f126a029405480a70486001c9e986c3044a1a9c0d18b5d09be136ca4b8b66815b049c27c801d0026146428f80430a822dec3728b510a9220c43ca93d501fa02b434683e1150102b600e80130022010c111802902120cdc3668063863a329c910814505aa018ca20401d803a02b428c851f09f21524068882e803b007405940d190f2007462940b380862c42056c04913c6007605980d1015a03fc0818105003a00a408d831709f21464256851f002204cc287812f0a9220bc41888791a663fdc48790e914461c4c26e8c0b08e22c7c0a28665076d04ce27c8519094e147c2a4882f10f240bc5a9411b89f21464256851f00221504aae8b410a9220bc41888791a661e548748a312b062cb407e82dd027e0514a39828b0ce9041607f810301a202b408280430a821d3c5ea84f90a32147c02185410a9220bc4188879261e07bc16e93fe820b2f545a741038236041407f80b30a3212b40218103168604be28784f90a32147c0c341038166146425381028237034409e41058a32147c0b440ff81a2049c08284f70a32147c02480fe820b01244fd40ff8a9220bc43c88c90c6a27c2056c0b30a3212bc00e8029020a03fc06880ad0a32147c27c80d1016632bc2a4905f023502b628f80ac820b04cc05940ff81660074014947081a304bc05980ff01a204dc18b84f90a46004400e851902e6144434594f1028609bc07c810482872f5421d814282e71464253821d164904de09980490086007428c84a7050627cc44094f1100e2ecc4f74133809227e4257851881a303fc059812f003a0c94068801d0a32129c0248bff026504be0598519095e007402481bb025e09aa07fc519016612bc25380fe820b11fc07e936f030103fe28f804901fe007408194f10209040e0218b6681ff010c5bc40d1a1d6187c0ba40b3820602cc09b851901fe3344417887902e643a427c88310f2a560c07e8ff7003a0124008854102fe3c143328481037a0dcc0d6917909ba1134068417f8a3203fc668882f10f205cc8748b2c82e703fc27c851919a220c43ca958301fa3fdc28f801d009200442a0813d1e0a19940b49179122a137422681ad01a303441db41698092041209ec04316f503fe28c851f0092010c4fd84f701fe151a09bc13d026e040c0598bd50a323344418817305ba05a45a784f90f2a560c07e813f0092010c2a0874f1ece09e413a81ad1f8e3f9478581450882328c145808d24d505ce09e8137020602cc27c851919a220c43ca958301fa24640528ff700220074111813f009207dc198817303aa28b4782860d04d61994a4089a706e628bc36194bf097105ce09e813701661464668882f10f200740088545105105a60218541261e05a209ec0b3026e04f416e8523009207dc021854113f62ec42a388311fee1c4c3a786651ece2a3437e827904ee27b47428f0b27422eaa09ec519009227ec51689f8826f040c059813705ba049c27c851919a220c43ca958301fa04fc00e804903ee004402185410e9e3d9c0d6930f028a2bc45008ca305162dfc043828e826f02cc0218b79008614645168b7a8167040c0b980b30092007428c813719a220bc41888790f2a43a409781bc826f14640248043098a03fe09e882e816705cc08180b3003a13e428c8cd110621e5448c958301fe00cc41783250a22010c2a08bd5014e04dc0fd87510e52079c0bac61909b104de00e812f0022088c1928331055214442a0872520ce1a0c39d81f5269a28940a2843f1d7e3ce403281b1026d02ce00e8103025e05cc02489ef176620bc41888790f2a40bc05941738206007428c851f009204bc082413d90f20a0a093c049008627f2081c049020628240b981270a46151c417883110f21e5409e8519294a43a459241738092040c50481270a46151c4188795027a52947fb8b65261e407c0dd82dd008615040b4c74f1ecd) (q (ReplayFast.packedGroup 6 0x14400885b306fe175c12e919b0776020c06b899281f713bc0cf80dc81b72f942eb807d01ae02e40b68113097e1b0c04f8c7702e606b205cc159033602e428381ac817311fc95080b881af112490b40b9a1464332008c0d1000e16cc0288be50bae09748cd83bb0106264c03e80111a8e010c89f8173017213bc83e83e307ca428c161802701b606740cd89ad048e0a1a05cc5d700fa126483e4011800e01445f2919b06ca16cc2eb825d077600ac0ff808303f2264c0e58011003e027c09580b909aa1374536861b174102e61dd89930bae02e406b84a102d9035e277850929d606b2008c5d704ba0eec4c9807d0172036406d824f03d62514407801081730eec90b8992810701445f285d700fa16cc0038083012e009c0ef80b92622035c90390df20f9035e228845304de116a05cc0510106077c203841b00fa025c01385d70b6602e442b8d470fc61b44021934f01f6069c137845301ae28ea0efc0d1226505ce2eb807d1721020e015805117ca175c12e919b010605cc1dd81ff00fa219427881df238605b46408099050e093454c41df8106014401580070b66175c12e919b02e621941dd84f105a24a74203841903fe01f40ef84b9046a08c405c85d700fa05b4259801521a6093447281ac85a300ac003805117ca175c12e81ff00fa05b425f84770136475c83e4173974a4e4c95f4083805607fc02885d704ba466c1dd896b1b560e7c43282d101ce389436e81591bee020c22b92bf2295020e01681731036208485d8779010600148a58ac502190b4601581ff00a216cc2eb825d23360eec4b58dab073e21944b086dd06260dfc22b817310421f4432882d1158a368a189c3bb083619446d1430d94e6284c54087d714e90c2e02085ef22e223ea183c5c726d90bc6341925280ff01fc1eb804085df142c02142d3800e3a3c94c83ff045d0ade63c921704a50a5e1c18040802306a400841f99b0a03a46e741d787aa07e402041d591f6010208cc3530081041604f894e814f143c282831b0f2a3fdc487818317a213946504041966e029c58f82ef168601041f740a7856e27b41788b41020a0bbc5a1804116761ac459f831b0352288ca2e87a11fee029c9728b38814f010459d82f11682041415b89b113d9010615b89ed05e22d04282831b008223fc59b404185e22d0408282b713da010461f87930f3a3fcc43b80a7163e486c16940a785e22d041778b430e120adc4f683350d662cfc56e901f052d010659b852705e22d0408282ef16860adc4f680a5014e0cd435981a9167e288c0678ab3023204fc0208b010cda407c9e7886b01fa3fcc0c98add025a088c0eb816d03aa0bdc120853b0ce1075e16c8a7083ab339c538404185de2d0c384804115b904661788b4105de2d0c3598487056e27b40eb829d14e1029e58f80a703aa2c040528b370a4e041415b89ed05e22d04282831b0352288c559898106562ce408c81211e0a2f44332860d2b2229c20eac1050a360b4a053c0a5166a2cdc293810505e22d041778b430a6a246c15b89ed167e1d140d48a231876029c90d832b026a033c39f8ab30f421e948e886af0d5218c40ea87950ed626ec2198435099e0e1c63d88eb16025294474882102e50bc608282ef1686309408282ef16861d0c1198ab285df041459b80df05a50bb6299844911ce34f423242d38352288a163c0ab29ad0aee195940c856f06ac082429f88923bf214ec2d3053d0a5e5808ab327a60102148c4d52b3d0a3e1108ac881f303e464b428b864a307a144c37b1b0e0de2141d0010b5e20dc86683e306f502a619880a884fb521c44f426f80ee47120f9c50503e509ae17a825880af0ce402b42658c6a14b43c9887907f9028e11493830146094c81c903b069d040e0818a970e1e040c548867314cd096e619824b948e013cac9422786ee546c42c42259b86088605589cc833311840cc421d8c3a2efa10cc0452375085e8068379008a05b2102c2d3115507ee52c863514b907e6649951d07660ea47ce41f58a1631c20f9c61511222fea0f7cafb0c6a2bf2029c05315d9079e16a93b483b74c741bc900115dd075e59f89ed16722cec0da8b0083ab14d41808223044e221a0e9c747056d07462858902839f142c48041cda4f23bbc60441c5886e04da0e1c2d3071506fe2b5945e837b1b740b941a1838a068418682fb018618345f041bb82ee138c27481791796009a0d9c30b000e0a72008c043002106961e58045237d068e36e818c83330eb43ec904f03150656224850b0e0e14cc61488a90fa613bc300895080230044102418d8022461a0c5c0110975061e00884bc82ff004426041738022130a0a1c01116c103fe4d894d2818b15dc942409d80d64bf2012c2d903d603fc0a7809d05ee45540a180c524ae265c012814d21e5050e07f843d029e050c09e89970b8a17bc377823f041e281a0a1c0ff029e027417b81eb05b2231207fc0d101fd045e04b94e681ff03fc17b8c012a26245a07fc14f180207ac1118097130e53dc89994e70696073478185a1042d027611195092051004e5ad8011013a2d040098b6d14622dcc067811712da03fc57541179462004c5b6809d1682037c5bd80cf070614ac400880310121e5482c87690f524a0c0c9811715d60ba409686b301a22ddc4fd84b10bba29fc16c81eb2a4e2c3c34d84910dbe) (ReplayFast.packedGroup 6 0x62448b9115024a025c60688ad11c601dc4364125875a0902085c01d03560eb400c8125021509068978188846b0eb400e81ab024a00620ecca7714fa19ac53f410b94a6076400e81ab14a6292400c83ad218e042c1db822306724ca4a15886c8217006400e83ad040622b40854203875a0eda0ecca4904460eb41ef825283130eb400e81ab003206240928a4914a607645298a4914ea271c5098a6b076e29fca2e88ad0a0a0c6c3d08ff70e2640d4053831d0205076611182db0c46499a0c4c3ad003a06ac0854125886e042e5298a49061a0a2c09240ad9c3612346fe40379bbe355c1278de0803300dc00c80ad1326042c86394ab03ad042e00c8037149202b44c9810b14a6088c12a82ff05ea0ce451a823b03b201fc5b481890c461d2c50341d9815a080a0c4d24d25322ebc09082e30541042e95a81d7132e45aa056ca531492088c01b8019075a02b4085818905ea094451a823b117e54541e583e4831329245298223204250aa056c2231b6a01bc8f6823b011e0bd40079296806f02b401b410b8446095c12a828d0ee9035e6c8825d1b3901ce6d983211b2100de1d6801d03560064039803704060f2c03980d7222a47f408585592b75042e5248a53044629dc08581890082118422f8d6d1b6204ac95190188313363c0748dd68217093c19085591b21035e6df83d51abe0c846b340ad875a00640b590211492294c21e822328560bfc17a8a3502ca08ec120861b296e36d4150836104ad01ce0398a49087a103411f4073a04e493460b926714a500de056801901ae00dc08580e700e500de9e38037087901ce6df810b05a203a46dd4037815a00742838019075a2924529822304a60bd419c823b031200dc039418988920fd2085cdbf031203946b0825d1abd035e0568019003a294c86385070216173c6338257002e14cc2248a470eae4e3406b92a323ae0fa4200823f149106266a98d5504ba3562092ca75138e284c53f8a6b14e60c6c15d40ad9492006400e83ad087a47f48108073024202b411f926b12ed02b65248a530446042c3108401260208ec17e839f076a55dc093830b0c7a156401040739492294c111841d2382188430d844908960b0c1da94052aed006600e81ab075a0e8448b83a1075a47f400e82690ab20e841d6801d077244bc00c80dd07de06ac8af807304d210541db863d0c7614d4128873d0806088c2848203080e13bc07d8125063a08d405681d902da11cc0c441d98dda0b9a092c73d047a076409244079176030a1f7c3ad003a06ac1d0915f225e006406e82230b060f7e19c83b794ea284c06f8a8084d30e8400e83ad225e01dc039850904d20a442ad86430a6a0fba134c3a1075a007489780770772075c0d5915f003203741118073221209a42c182ff06720f7c0b683f5076e2e5437785c702210fd61d683efaaee0ed21efc3a1075a0ee4897807710ce075a1dcc03f27c10e8600e81ab075a0ee401f8c03011e261c1ef83cb07410fb65ac80cf145d0e86711807107ca01b46fe8e1b04ba123470983b5074206921f2ce231c4a0adc70d43df807e023c038806f081e294c1e5822304ae50ac19c92dd07be385470e826f1c5d0f7e1ef8e110642387a1efc25d056e385a1ebcdad1b660adc6ce43b987720eb41e5ca75019e284a1dcc01d03560f2c5248a530772388c02082d1049e384c70d90851c490ee61dc83d51c2a0c9c1018e2e87ab010412782031c2d0f2e00e81ab1aca29245298d630772357c19082031acd0ee6111840f16d2261c17a93c8876f052cad043b39ba637841908dde8757026c1d543b194c229dc3378a7c875f0e64317906d063a0fd2082c50708924bec08284ee875b06a400e43ab88060fa21d4c7e510410e9e39a8904874b011c06889f687471e440bf43a18a66256a1cfc533045d0e76022837b0ad6393a1c6c5bb0dae0e321cdc2910c850e5e36e85bb071b05fc8e9833087172d340cd8b028713409c8db8bf520d50e1e3a18232870b1afc10e4335a0ca0cd208ac2471f7d021e1b28707022a03dc23d83e3010e1f021c1c43721d90dd62998535028a153c1ce8fc286c31964646435d8c3a16c43904359937a02ac5124355937a2894513890d14610d4e0bc817711c50d3e02282888697135496c864281d702ac06780eb0ef61df47f98795068b317494143439f463e0c12e8fc4867f141c21c433b8a66035c97d418b873e062a0bfc39f02fd0cde1cf8360866b0e7c1ae4333873e4412198c39f071901061d78040864f0ec40204321875a010218fc4b700810c661aa8040862712c402042f18952010216bc3ab00810b461d48040856f0e9c0204287874a0102137c3a3008109761d08040849f0ecc02042478bba0102118c7db092907fe84d82b6818b1bd406241eb8a02242a0cac743032906f61d981bc83bf13b416b41d18a220bc2030c061251507361e081cc839f15f419041b385fa06ca0d2c5a5034907260e7804283730744021419f8372010a0cec2ef2aad066e0e4804282e7141448740fb82662e8a06dc1330c21035e28385330892564c2e9847d213a003414140b9886a13342184083a0ce2e3c390407d89fa443c236402b880608ba008c49b0942105a003c00700a22f948cd83bb005607fc2d985d704ba01f4041899300220dfc06880db1dc204fc013809f01ae02e42ca80fa81af))))) (q (q (q (ReplayFast.packedGroup 6 0x6a435c814d0c86075c272816500860a14a96929b0d4618fc2d880230182261c48b803f07ca023c0a789e101060c7c8a84083816a28a2011c23f0046020c14783b28047008c55a41df805606ce35c86c50e95020e060831f0a9a0eca021c04503b500ae00e86b9029a14cc021808311ce4bec3638c3123364274006818902b610f40d982c5060600aa0d9c309005700ac1a341898892141c16a89a502ce0bb419f408380861ae404182d505b24a6c9ba917f031220dc0ea41898c5e4dd494d909d054e142c36282b5059626e417c832520722012041c0430d7205340b681ab22ea020c0ea807f2336155435f86c7213a2e5414c829b288225f41808303060a475c0ef888920da15b41d582431531020e2058533010642ac5ca906912cd020e2d184a50d7e259c26a80828087010c0a6853302d64b6425284e50d8e1afcad081ab06961ae40c4821d0466419c04182f70b5e0a3482a4189829a14cc1a5843d0ab5010e0a692d92b421ae431792d90d7e010c36385330ab61ae421e8189043a41a20c4c14d0a66129427484e50d7e0b540b281b32b4206ac131906d031251642d4831d27ee0a366018ce715310a1e16a816512de0a8c17a8db511050a1616a8263050a1b1c29986c5029a079c4b7922928aa36d4a20915506021afc1af82c30c8a4b64a08860a850b14cc0a6812125f64b640f342359ef23ebc19081e11f69085682080350429078e2118a6d08420f8c0c2864283c340fc01a85f681af0a5c7d3406b81ae3e340358dac80c718bc7d640618a121e3202dcef904ba3c2a01ac0350b4a17ac02d919b04120fba02dc0630b4e00d4076805b0b4a16842d185eb0ad6078c7ae8f7f1fa63cdc01e92810f56191c11a8e4f054e389c0f08060846b016c01a85a103c63d742d18fd30b4e03b42d28f7f007a4a043d586471e6e49747cf406180c236940208fc283c7169402d80350b4e15ac2f582131c9e018c32681e11f023e8412e8fc280c7169c01a80ed00b616942f5856b00c6084c7278f851e7222347d24063806a16942f5820923360a347c240358b4a17ac01a806303c6110411a919b018f035c06342359b023c9c0208f3c83c717ac03180350b4a15ac1048e4f1e7a3c9c12e8f3083c31cd481c41cd85563b1a06bc0d705a201047bc40c79b5a222c035c2871f5d00d60f080350bd616842d1806300b6169c10985a50bd201ac0f18e3b039a4672035c441087a142403583ad018d078e71d825715d1031e89790a3084900d60f085e9018e00d457481cd8b4217a411a8abe806b078401a80c70ad617ac02d85a70426393c22085a50b42168c03191c7039a40e48ce82350672094c9d48ac1153a19b478a8f990e0a3ef20e6c5a70b4a19347dd8f970e0a3c4a031c5eb247d00d62b585eb03c2016c2d382131c9e10f41f585a50b42168c2c580351f523e243828f08806b00d47c9825d1f6d00d601a8f771e923bac92e8277252100d612e845f1dea3d4c13b803480b7016c0f185e900c60b340e681e30422169c2d1858b1af636e46d6803d01c2117c3d887e1050a0d8a166c0e7039a078c02d92790bd617a4166804100c638c2166c1cd03c6016c93c82110b4e168c2c58d5d1ad200f407087b10fc20bfc1b1845f1ac907362f485a50422078c02d8063035b49e43d68d9080c715643a987510c1207340d6405b80b6078c2ac81e30b42168c2f582cd07be0c9403142cd80b617a43a9405b803a016c10885a51b223de42f582d10b4a078c445805b8bd60b341438041040e169c2f48f2b1de203843d5864700b63eac7d7873521dd0b3610885a70b46162c1668d731b3600f407087b10fc2365422f8402859b081c10885eb04ba0b3491d8d7e859b1eac2d380e1042235da142c5eb0cf1078e2d382110b4a0a1407682070b42168c2f585e90ade162c1fa832303c6368c6cf82cd08be1ec43f0840386c60bfe17f801c83c70fd41f780411e663f0416687ab0c8e016c7e192b51c46078c154913b02210fd61f78f7f1b163c7c16687ab0c8e016c7c092b501ce384a1f7c3ef1ef6362c1688f7087df0fbc02082871f350fbe6c9825d1b3d0f7e577844287ab475c9784235846a2c4a191cda700823f1217fc3eb040e08442d385a10bd610f407683d5132e03843d5864707be0bfc8ce8b13064608d44c381a9225d0f7e2b5909d0356261a17fc2ff1b2649746be42ff850e0bfc02d8f2887ab0fac21e85a10ad60f7c1f983eb087a0fbc1ea80d101810fbe153909d2912264a1efcda307be0a9c0738e2687bf3e7c1438da287ab355c1438dda87971d0c8e343b9a7d24b8a0dcc69903710ede6478c77074315ac1aec217002e4272185c6ef03ad0bfe1438fa085fb2f0c5a842ef8e8e1cba16dc61d06e20d7434a8a850b690aee7e08fc9056e3e7a142c0ed2afa00f46c542178ada0dc41f441119f8e3e140208da8808713540a684d3094a466c0218507029a0bbc2aa850905aa085c16d807f12ce155c35c86c70576098c44182f50222446c14242db808605341a542bb8a1a010a150cb9306b509460eb855907ae094416882d71fbd0a366d482871f490a2e06f8a2884d31964a8642519b3a3ed41278fae84831c5c48e423585ea1f72101c5fb107d062686694cc824b141c5589592815b02b4711410b875a042c06e8235021600740d583ad0032080c52483390446) (q (ReplayFast.packedGroup 6 0x1fc0eb840505ba0b9e0eb807f0e0e0c041128369072608742c2897a84d7005411d816b004608941c2423b841a0c0400a8283056a1d2c35d870902d608ec16f82d505b201fc0eb826b080a0b7601f91d685b316848c6423b841a0c0400a8283056a1d2c35d816b0c1a034411d82d905ba1684061873902aa254419483e30c0609ca16ec07f080a075c1808283056a1d2c135803f26950a7e712824f1ac509ae0eb807f0b560a0c1808405044a0e4c1b482c311aa4d2a11dc6c505cd005600a820d85ba0b94085401582ce05ac1d68015041a0c0414382b50e3e1c5c1b785ab06fe216c8fe8992844b171ca3e420d82d6058400a8301050e0ad438f81670e2e0dbc11387070c1a034403f83070b42484c10680c3044a13bc300840907d218a4050823a844b0c0414382b50e2e113c39d80c101d22ad4110822516be03b45cd8dc481d337940748da6844f0a1c11381e100fd00560b583010f6600540d4803f00fe546c103c2ff053d00563d9816b040e01fc0eb85ab072604cc3128601002a09ac17f836d11aa475a135c62b063a16ac3128603287d00560b5820700fe16ac31286031e0618ac0b383ad25a20dbc1bf91fd002a09aca1f401582d6081c03f816725a20dbc94e81d7002a3b845b542078f6618ac0b3816b075a168428b92130c4a0b6416f82070afa180496889a908e21b2c02b8ae488e30dbc152874b00ae03748eb8921132511a63d99213011a06a2232c0c101321e6a22ecfb105a236ba22dcf591e8e09747a644539f963f0c15b8fa082ef3dec7cd826f1f7d00760bb801c824b049400e41e383c60072030c06100390f2e1e5801c83eb07d400e444da0d20072221d1c700390bbe177801c86eb0dd400e434f869e0072220d5a100390e6e1cd801c87130e2400e43af875e007221fc64300390e0e1c1801c867f0cfc00e443ba38200721cfc39f00390e1e1c3801c86770cec00e4439a0d6007221bd1b7003910d65f3801c88634c5400e442793560072148c29100390a26144801c84b7096c00e41d383a60072212d321003906560ca801c838b071400e412f825e007209bc1370039049e093801c81ff03fc00e40498092007220fd35500391076639801c883311a400e441591160072208c8ad0039102e614801c880f307c00e4403936200721facbbb00390f7e5fb801c87a72a2c00e4021804200721d9c8e700390eae4ba801c8733291c00e4095812a00721b7d59300390d2e41e801c86474c5c00e430987320072182d07500390c0e845801c860314cc00e42ff8a0e007217bc53500390bd63a1801c85db14dc00e42cd886e0072165c74700390b163a2801c856b156c00e42a78ab20072152c55700390a662aa801c851f154c00e428d8aa20072145c54f00390a1e285801c8507142400e4263969a0c7c5a3425196b20c7c5a94217803a156410b424b95fe3f3a11cc56b237d08de1b78b66842b429ca1241f38c2a28920eac3d303a9076e128801c836722cc00e4105803a14cc08241ab9d4e12347ab41a98bee00d42f741a7801a467a0c4c077214505de04f809720e5050e0a18b5303121d0c5b38177051506265a98143064a142c1199067168e18340c48a290b962d9c56b852d034e27cc16387f50ffa21e43ce8c1d05d21cca0d3c143046606240d38a288313050c192818916ce307c57141898fae2d1a0bbc1a9028504962288642802b06cc00a405385ba1d2a00aca99003a06a40a680150736037402991db17390056011801d0a6606ac362814d0c8a014c1e683c10b8e1ae4ad0864309aa139427384e9089e04940b680150bd627fc4a0921d003a06a406e8347047208dc8f88214802b17c41528015132d0496011801d00a614cc4d581ab05b2237c4cb80a514b2271452b81f314b5014e36286b90c8a00740d48ae900a63f8c7f386d702ee3fb416a8167024a18ba0bbc0dd1eda38e436e89e0818f05e40bb802680573f347c183211f8900560238014804700ac22080230ab200aa011c0c7003a00ac01186b9029a56841258a470d8e466c0c4909d0c82005c0ed83ff02b60e7a0edca472b26092c299815b03b5031e01580230d7e1ae400e80c7050e4b64363843d03c2079c1318a7883cf3f947de82b71fd1040e7f28fbd04ba3e62063c02b029a040c14181e704a2031c142c2192a710a0e081802b05b20a0c0f38250850742b406385a52331079e363909c820700ac06880230d7205340818167172a078410b8251107a466c5dc41038056008c35c814d03ce05b416c85f7001a040c10b4263843a471a10bc07303be222c1938fde83bf093c0208f9080e701cc6d64103976e54e48e381031fca36e41278fe880f340e4278402b8d7200ac03c81e103ad01e60a6802b0d8a008c35c816b003a06a4ad0828702ca07848a981df1f8a3d6473a8279163a01e450e41df83be085c7a68e6b0487118c850421784ba0adc7be8ebd1cee4a645cd80ec83bf3e8c15b8fcc816b3d440d28f4480574b64363849f09320a9c84e802b0169076e806837b042e31da05ac03f00fe056c0688993240e261a015c6b903c1008e0a6802b02b60074299855900464bec36392d9213a0034942808380fe0a0c01fcd031a0e093c5da40238056077c38d801d0ab21b1c942802325b2427403f800d03b5008e015801d03be1b1c94286bf0e361c5c3a185590356) (ReplayFast.packedGroup 6 0x475c04d8992802f05e42e982ff077a0e644348707113a0c4200ac01107661124003836f087616bc00a836d002e0ef422085c7029a25a408494d8802f112421d801506da0dbc2d782ff060203141c883bf072604cc0c284a311aa05b486683e71086009c4d28151012a536200ac44908760dbc008830102b607841a7833f018a00fc007800d05724332008c44906020044a3a836f0876056c0f08373018a174c727808280230ecc22482ff060205940908113002251841b2808710d201fa008c1590882174c0b2800702b6078401f807f073e0dc41f182c312a240ec2784007860203d4003801b00221124a30959b06de056c0f0841702ca00fa008c01700fa010c008812d002900460158011000e005c30e8617012a1c1c180828301ea0eb4306918d0b8e27fc046838512be113c1c980a10186036418380fa8087004400380170c3a185c04a8301050601f407a860d019e14bc02185c7070a257c11883810f4a030c3b580fb07b210ba021c15f0056001c00b861d093a435c0dd402b802203d40f04015812a2d743d3948480230c040038283056a005c38f8623012a006c07a8015075a034402b80230022057c021802b00ea257c062817708b6139447085d50db610e42299563225e095c0f7407580ae4b64008c057002e1c1c003801503ae01fc01f931d0022086202bc017000e0b9c00380170c460234524401780ae001c00b8621002a16842d5807f02ca057c2b58e4f29ca292202bc017003616b400a85a10b5601fc0b282a301ea0f3c53c8342802f001c1808283056a03d43a58155002e001c31383e30c06015c003830105060ad400680f50e961b1406883290e72068413940578602001c14182b501ea1d2c38483e312e61b1430180d1065203dc3c483391531005e180800705060ad407a874b003600541d681cf0252015c00b8075037e410c09e8197225e03a40b2808d048903a60748abe832f189c301904315320c040038283056a03d47fe8258827b1c2493180f709ca006c180800705060ad407a8015075a06a484e931d03ae116c0bb84390686059436d912f05460f94554873928f2278203ac6c11375015e003830105060ad407a874b02aa0054003801b0252498c013830105060ad407a874b0e1203dc27281cf075a03440df80bb08724c74471899301ba01d402b40f7800e0c0405080f682530474a0393d10546189c1f1838881ef03d41808969004e12941c992d903c24c7403f40a1850605e4812401b8602001c14182b501ea16a438b874b00361aec34e401b8602001c14182b501ea1c5c3a587090b521124360915d24c6230c09480f703c2256c041400781ea0c0400382a104d60eca003c07d01ea00540688007003627bc5a280a1012a0bca050c52f0c1a1ecc5a792130352037c5e8808d16a219dc36281968037034430680f500fa028400a813d13e202ac10380c103f2006c5ad42079bca377c36d8dce83f302545ae80d113e2183407a807d0142089c13e8b04827b183403e80eb01a203d400380a1002a0eb43eb89fd13b6025419c862b027a11a4841891701d307e407486db16bd03ae16387f50ffa3fcc3ce834481432d344fc8b590fae2de404a801b16ed001e03e80f5002a0344003915301022d344fc80eb16b1001e003801500fe075c2d5837f09460862003c267002a0eb417f844907664e3c0628391072604cc135839906de0eac1df8113097e05e48eb82070c02102405080950e3e18a416186bf0d7a0cf44c1924d000e086a135c7170c5626a4103426784ce0bfc22483b325a6031438b92d9007e081a133c0f5002a183418082a12a3601fc8a98b4d05662d8c44c8896844f187c1808287056a1c5c07a8015044e46348a942278c3e0d0400a8301050e0ad438b93d106fe186438f80f52236072c13382a3058605944da8226840f0c04103407d84d60eb4519807d075a034416e407d84d600541d6860d00fa0c0c519809514622f0c9f588cd142628a450a80a5020e0d6c50d41bb85060c041e88719080a106c1b4813309de06ec598407d860201f407a815b03c2031496c803f082e01fa062c43f02be075a03ec26b01ea0eb4148844906be01f416c8a29145e28c418f82470cd63efc0628fc486bf0eb413580d114660b7604a835480fb126424e807c85b30254519407d85b20f441a883ad089228a4227844501ea005430680d102da089407e821d00fa26fc4668a4080fb0b744e0866b00f90b769978a3085b3112414884e909ce139413580f5002a0eb40688165011a0b641af83cf0b560b7404a87390d8a05544a883890c060a8c07c42dda2a6290a150caa711f20a1c15a426b875a03d439580d10602289c150874b04d60d52150c3ad0c6a03d451780150c1a0c0414382b50e2e453432980d510a109ae14182b481eb09ac3588301026e0eb430680d105ba03d41aa861b0c42203a07ac0d10c1a0eb4358826b05ba0c0409b801508e227f46f88a8101ea0a8430d86a488e3051c1f4d3eb17a203944d142dd939a4fac0728ac3142a3fc455b42a193fa0a8411540f596a228944f780ff119a0a8407a426b8d620c0409b83ad16f605d4518423b889210ea00ac015050605840b583ad0c1a0c04106823b0e0e025430b861d04d60b748c680c303c208944ff895f089e0e4c27790a3060f10244c942dd802a0a0c11d870702d6))) (q (ReplayFast.packedGroup 6 0x4f1c011800500060f141e1800722a1000e0af805b278e05940a8802311c60d4c154806f0032001411d816b090e10fc35c92270baa0b0415e86bf088a139c00480031e9e398403385bf00c703bc02fd18b066100261148a49254a06dc1d8862f1d89000e114809100de000c0338a49254a06dc1d8806280070aa402b8e6d0b7e0cc43f387e920ca42c4831813b0012000c078805f1ca2167c85b833709f6024c741846b0f9e202c2d48657040639fa049ce5104ee071a02fc847079e0a9c7424057807603bc09d878b20c642ec3ac87e91266159c0d783311de208047d64019800a3dec20a800580b600140118018800b001402d815f02d6059424383c501160f0c003805f0126015c72f409380be05ac00283c31e8d017e00283c3000e0d4c04583c5072201c402d815f02ca0eb424380991cce02bc6698eab01de017c79181b10556019490583a30f161b5436d8f911f1e0a9424c91d72146385c0498759006600e46eb8ee901362e049354093854a001c045816501a2024404988e31bae054493194f7018253641c3857880bf121c0b2815f000a0f141e180070132399c02d8353015e3aac077839100e22a6c154815111c6024407a8e171782017c3c583a30db63e3c1008ee9035e00e43ac40f587860f1491a84f0815f0e4403884870dba05fc40d8819217642c432381fd21f219447758ead01de15847928a9b04020aa47c9920b04f2118c000810c813300141e1800706a6022c1e2839100e2059402d815f090e015c04c86dd0b2205fc40d881f20ca42c442592b3015e03d419b889901da080472b40f5890e1b740bf881f10964acc00080031c86395c1d182a91535030605d80c1013610da057c591007a440204cc48702be016c1e2808b0786001c02b81651ced015e23081990076062c40d906521760cdc2c5859f0b2e3b2407c8f0c800b016c0af8165090e015c0458099079e0a9c05780f501ee11840cc803b0316206c83290bb066e162c2cf80051d663bcc07cc0f92429001601d84610316206c83283370b3e162c2ae8819220642ec0cc8331000a019c9078e9301f309c40ee40f79d12121c36e817f103e212c5cb8e7281eb015c04c83cf054e3e44057805701320f3c15384870dba05fc40c91031ef2057c24385bb0662019c75740af80ae02641e782a702d6059424380ae81d3019c19840af9ed239940cc8f4a8133057c02b843f09aa016c18083cd056a1bbc8c680990d8a1d2c0fa8a488133016c085405780b60a5404c82a70087010c02b8f7c8133057c21f84d506020ad403cc0af018601d61908fb480b7057c0b2808d00ea0fac03c80e9054e18dc04c86d501ea083c10486eb13d2040c069859b00b63a2c01e81c70f621f841b18a5508be3a1207ac0af018639cc7da818d1f5d02660f080af018608d203cc08d25b20214044808d00f201d41808b9f05a623b4153828302be05ac0b28441034a400439086fd054629e40f34079810a2e7c03a8283011a008c044815f02d605940688301000e0ad40ad80f5088210fc09281a5237e4a648008a6d004e0a8c04c80b100f2025439c80f881eb02340ad8085173e02240af8165213a0cec11c40e9800e01d4046815f0602247496c84a481b328a40678b1481a71b544f48e691d5e10547938463018b09e43e440c384de09747ef40af9ef21054041c2b71f2101d603a808d087901d60b2808d01120a2411d8023010a057c0b580d1075a020c03a80af24c600ac013809104c63dec7ac8e751d7603bc08a8a3716660fdc0988db504da03b2057c23b015e39d45a380d313dd02be11d826281071ac4180813702ca0234044828904760eb403a80831712228451c4083811a02240b28289047601d400380d1168e27bca768b03156a0f8417086e9049501f617f8449076605940088cd5120d01d604683eb02c6022400380d100ea083c1088209135e03b40d7807d06320464041873d196a08fc07094f729ce045c04c809b08ca1eac3d78091047a094c09590a5064a030c7058e5f02be02bc75040c3818639d413a8ad88187121c0c386d50db618bc7ec8343054a475a041c08d01a2001c04483eb02c601d4107821100fa046455c407d87d63d1c03e8dd3047e088203ec0ed035e53dca73811708ca0244709812b1cce00e40e0815f0f5602bc7544075811a021403a83eb02c601f4848804280fb02341f5816300ea02147df8f7d04ba42447ce4075800e13c202bc25d1f39010e0bb82b706423dc2015c015003717240d44015803600542b585a528f605ac1e881a8802b006c00a92630022001c18080430b8e0fc4a6c81e127da257c0ce82df0055010e00d8011012a1c2493185c703c217c416f94e5005702340a583d1060212744b382a3253a0284861401b802a004408e800701a20c040b28159087e0e6c26a84e509d2113c2e3913b12be07841e885a5021203ec1bf8c81243a558c5364015a4c6001c06883010046053416a86c50d8e10fc1cd84d509ca139c274801502ca0f442d280fb231a1d2c0ce871b17d207c41098c81045a47c200bc4ff102611b200ac6c705aa0534a3d94e50be1003e17f833f007e003c4cc401185fe0c04008801502ca056408f84410ba6005c0ad81e1007e020c8eb807f06ba096a00bc01502b211042e9811f022604840b2801105fe0e4c25f8179002e01fc1b58133020a) (q (ReplayFast.packedGroup 6 0x64000800b0792238c003805700be3bc47958ae71cda4f1c91382c100720aa435c8229052654147d6405f80b6000c0af803d0882002c1e4812511c6001c02b80010032001421f844f09d2139c0d2816b02ca121c03193c7244e0b0415486b904525414151805f1de6393477b86dd0485017e0328e6f1f6609d402f40658dba2074738827714cd018e7968e551daa1b7487c90b302fd015e813929d01620182005c001000a000c0af805b007a1104022816500464a6480093c71daa3cbc74b8f2b17363952000c019000a000c0af805b007a11040d2804502d605941d684870002002c02b93e1253240041518063056e381c76d8f3f04ea118c06c40639d363cec7028ed901de06bc01c827521f21ec40668a0e80af121c0af800300b600f422081a5000a006400083c91e663cd436e85bb02fe2064881833100ce3a62005ce591c7e396c0338397056d000600c815f00b6000c01e843f089e13a42738441034a0494022816b02ca121c489806f278e489c160808f2492009c15486b904520244a8282a300ae002c36e85bb02fe206488183310002019c031881d01d9018e71e82931c91002e243800b1d0e394c36d82771619002e0058e931e1e019c07786db0745002e13a800b1d96017e36d84631635015e02b8ec11cfa3c1c005c06701de002a02bc0571ca23a0c13b842a80af16ec02b8e911d8a00e4149405780ce018a00cc0050006057c02d803d088206940b58165090e006402b8f191cc23a8c7a78f63278e03bc03385bb0552017a02bc15f00b6000c01e81250032238c0488005087e13a422081a506a205ac0b2848700ae02d478d8e631d4a244c9e380ef00ce3b8c154800ba41606bc01c800a80af057c02d8003007a049400c88e3000a10fc22784e909ce11040b5816500ae3c5c72e8913278e489c1608edf0d7208a4a8282a31eaa1b5c231827b1635015e0af805b000600f400c83c9000e0494471844102d6121c02b87ff1ebe0e340338ea080af0f2402b4019800a000c0af805b007a11040d2816b00464f1c78c8f17056e3c6a002c15f00b6000c01e8441034a05ac002801900ca01a415b841d1ed101a600c800502be016c001803d088204940b583c911c6001c24385c300d20cc43f490a502fe0f240d280570ffe454a02bc05700c1019600c85c300d200140af805b000600f4092848700ca0f244718331000e1fa43f690a50fca05fc36d86dd090a0f2401e843f09aa11040d28ecb00e21ffa032c019000a000c0af805b007a11040d2804502d605941d6848700460adc9f0929920020a8c0328e471d263d8476540658556460c5088a6f019e37ea00cc0050006057c02d803d08820694022816b02ca0eb4243801900ca008c9f0929920020a8c04580931cde3bcc5cd8fb281270aac76b8a1114de033c6fa408b9c823a347b08eb680cb0064002800302be016c01e8441034a04940b284870792238c00380651d663ad436e85bd0b1a08540bf406581220f240d8843f09aa11040d2848700ca0aac0458e6f01de482c1d1878b0db61d647d980390ffe078c77980b1204d022e36e8561075205fa00cc00502be016c001803d088201140b581651cba3a7c00c83c91e9901c60f180578162292200cd29920023b7c5cd8f54800b016c001803d02be05ac0b2800500323d3a01ec04500e20efc0474019808a0c042438019011e256c03881a520023ac47368fa722fa3eb200cc3bf15ce3ac42458e6c800b000c022805b02be05ac0b2800500320f2475d40198702110494c9001129a0a8c53040058006170c034804500b605941d68487000a0aac00c8331071e008c9f091831bf2033c5084019855604e43f6400582d63d641538f668007016c0af816b000a006400482a7007a000c02b808b04de3b1c15582951ec5022e02b815f000a00f4001808b05564b64758408b80ae05ac00292d91e9d015e001803d00120a9c00c800502be05ac0b2848707860494471809100ae3ac41558f4e80af06c403485c306621f9c0e68e611d4600ec0778758800700241538003000a3cf201ec009054e000c0028f3d00120a9c002815f1d8e06c400482a7003200140b2805b02d60eb4243806500ae008c74280ef007a04ec3c787bb052a024c8108a210192022a049d0210196022e70685611c5d015e03281b100120064002815f02d6059424383c3079a04944718091007a39847368e7d0b860cc48d78560807b00ec49140098012000c002816502be05ac2438f331f8639d475d83f700ca170445e4009800a00241528fc6801300240af800300b605ac18082b5007a173439a863f20761c3489d864123ae015a01ec30109ca135c30284a5074e0ad2004c05b0d72042a001c019000a059402d816b01a201bc9e3802302a2022c1a988e30006002402b83c50d7248d48228249049a1744154823b0602024c15a86c5050e40e4836888f1e163f7c7b38fe5007a0a4a049c00704761cd481d863f2072028c3a5870d0f9e030419283f480af008c36286b924320f3a004c06f00b6000c8228249049a174491a816502be4f1c0a8802311c60d4c04580050476034415384130d8a0b3435c843f2076425481c80a309ce223c3e7846507623f92001c16502be016c9e381510046238c048835305520064002816b090e000c7408f651d863f0c1e18fab0baa019c02b400380b6) (ReplayFast.packedGroup 6 0x10f409786b11532101c19c86af024e0be434486fd007a05ac0ff81d480a30594240404f841a1bf2023ca77178629ca020cb7b05fa2d9a01ec2c5050e24ac1e584310b720c12019c45d056e093c6cc400d854e057c001400987b610b2001c00d0066000c96c8074800700348ed8009001a015c10480330012003400183b503c21bac0818057041e05ac023802901a600f4ada8040808f0594006400980660034023803900124352023c00d23b600cc006800918820ed2019c00d006600041da90d5188100ce006829900020ed4146816b02ca056c014843d07fe103c86a8047069636d422b804f1a523ebc7428f671bda3cf404580ef006612147f287b704f20df2027c15b00520c4c24681ab19fe39cc798808b018a3ef2023c00d000210f486a83ff05320ed4146816b02ca01140ad8029008e06948ca8457009e123401e8cff01163ef2027c15b1a5201040458fe4808f056c0238d291f5e3f7c7858e851ece022c14b827503ce1bf415186d9162d011e0ad848d19fe3be4739808b1736079a020cf0b15423a1201ec02905e20c4c24681ab1e62159477c400d801a00b602f811100aa3f1c7e7824f1b510036006803d005a3f7c6d682d71f5e34a4020402d801a00b41eb824f05a23ed2016c02d007a01060ad8064805b2f341278d38801b00341c0806b251e56ec006838100d600a424683b503c211043798284801b00a40168041001a01ac02780511ce63be40f086eb17363ef2006c02d001a42b2020c02d001a42b47d7402d805a3ebc6d69279151d00b6023802d0082020c035801b179a17240ad843d0506019c8eb4047a51e011c02ed5ad1b39011e8cf953907fe056c93c958b073e2f340738c26805b06b4035402998d631a475f8029059a00b476680471d721724856801b23b6562c0068d710602019c1178ec7008254e475740479d7e00a416680471ae20b447634047805a3b3475f8029059a00040b2816b076a3b1c75381e10b8e015c14b825d0dd6046c0448eaf1da60a8c74a89d3251e09dc11f8aa2805b3b1c75f8029059a0c8415b824f1d5e3ae45ee8d708053011c725802d1ae200a47668ec71d7e01a41e48eaf034605ac7534047805a05946b8402d9d8e00a47668ebf0102011c75c80791c9600b402e8ed30b1e2f7a02ec0291d9a3afc040804700f2075402e8e95069611040b68e4b1d8e372488f8e9c80bb00a47668ebf0102011c03c8e4b005a3ae402e80690b262bca03cc0291d9a3afc04080471d7207547638b991da61b5c03c8ba91d2901e60148ecd1d7e020402381d517323b4c75c8ec7072a00a47668ebf0102011c0ea834b08ae16cc7638eb9108a212432390a5037a3a9c55288411d3901a676380291d9a0c8415b824f1d5e3ae41ce8d7080533afc01483cd087900a66b88ebf087a0f1c757803107823ae402e80691da216fc04d85e50bda01e40148ed30ee2440c19884870cb247ec36782f712a9026e75f843d1ae201e48ec8ed280f33afc1e08eb900ba0f1c7578a831d8d01a66b88ebf078e3abc01883c11d7201747638a8300523b4c3b99065216201e4767859701c2082c19983371d2a392c1f9845705360e946e34055a156562c00683b32a71011e6b880bb05320eec7578ec700aa121c0348dc7008e0664725406980aa31ac63491d71ae20b34057809f016101562e98d7107763abc76385d920fa01544268e4b008e02746e340479d7e02d474e8c791ae23b1c12782cd008e31a463580d1017a026c03440b59ae202d405dc24f1d8d02d66b883bb1d8e3abc2b186dd02ce3a9a04ec09d0163038c6ff40afa0464d8c768864b1d9d02a64b38e2a81471c1c5db8c2b08860ffc045c65b0b5e13bc866845480f317fc045404d80720a9c03c804c814300747fa409987a20fba049c3ad1449022e2d48360800b022c08f800481230b54a93408f945e2de406f8b5880af0f342e380570be501ee03d81d6811708ec1b980048107562c035407d8c1a03aa026c04d1f5d01d60268faf00ea3de2026c0c3009901be1418422809b020c7c64019a5b2057c00083b50032171c2e6804d0c9e114a026c08b1f7d006603e83b505060f7c0b2806f009a024400c404d808a069404791be803301f414183df0da60594068816b00de0eb40228371189204fc16194650032251425c80f30c890066a3280bb003208b40268c950c8901be03e828307be011498e841b0b56425404886d30586024c09f860318ea009c042806f0be6114c12b81fa81270eb406e80a9204102462258659086901f60228163170e467c1bd82ff05de15ac1ef807d02460ed40af808fa0720aec229864b22a2022e7ce848d1d7901ce2b082ab21e901c603f82cd042e01fa033c6ab07c6157c1614065859e019c03240698532475a032c5d325e2019484e800d0511019e14183ff07a901961db900c80c717142d091e10016425202fc05f1f8d003e0ad81db007e481c007405f9b520b447d2405b88460f8c31f40578ad6157c0d440438e0e4334390403d80e6077c7ef83271f19003e00781a72155003e01e8c3502b6112418082ff007e13bc1d0837b191e0034007403da0160ddc0b183790ad61ddc0eb4039808605da01ac0350dde17da01ac03511ed00660688c028017049c0f04005860225a424e80a0800305940af805b000600f4220843f024a139c274844f000a)))) (q (q (ReplayFast.packedGroup 6 0x1c2402e8b6329da2c343628b2b28ba1e843ca8ff7256e30fc5e88f0501fa029430686652b2229f202ec011000a0a9c03e40538d622d7456180530456027420180230f4208c2029c6b115020a7411887a10f2a3fdc95b8ca91e0901061da852b009a37c402a828300ba010402f812d02ae01c41ef8b5d0462033c3d080531c4501c61f681930f4201c4711405f805a0a0c15a805f058a2cac90d81350f423aec038c0a7061e2d8a02fcb5d165e08c409a87a11d76014e053830f16cd0106016804d1be20154141805d056a0ed402f804100a6023c5ae8ac3019e02b437786ad0d6e075c4dd8ff528ca0182029c02d05060ad416283ed157e02b406e948d14f901060168df100aa0a0c02e82b518f2010416292f1013a2d8ca768091161901060168c791be20154141805d056a023c5ae8053019e09fc97886e90dde382c7018e2b1bfa0104712867300e5017e0268df100aa01741da814920fe05640af812d0a5601346f8805503ae02642d2805f07da2afc0c987a1231a3fdc053820514f23c1202fc02d1be2015414186ef056901761da82a7059a01f4964815f03b601ac207805d03c21acc02b405d96ba0a5c02e405782ae0d1a026c9f9137a01344f7814713fa1ac43598411076a27944f88527019e0a5c02b404d93f6017c4fe87d713e1010e17a86af0105003605c800c801700b4141840b012a0bd4005840d07fe010a005c00b032a0132005c2f5011601c405d800b153102ee97881d480e31ac40f08070809b435402681e10abe049c54c40b9a1ae01f2006c00d03b5025e01384b9012e018205ac22303da095204dc0350135021e0168283059a0d9448e8087022610ea03ec02d084e000a027c02d0506074c177868b00fa0b2c09b82fb0c2e013c20085c701f502c612381e106264bc406b404b805a012c90380bc80131fec004405b8506016a057c28303c5027e35983ae813b0b345e1409b879e00e2049c2ff115d022e17f82da81070a1c4634081850e224a03ec2cb29a901e6143821e80cf10644fd8873100227c44ed807913f21ac420f834d0c62149c03392f680f310644fd88730ff227c40f580a50a02185498989db10e21f0c3e283eb138e009482589e513c6098433682c9268e03843d5864722060abc30a885310021f14033865325ee02e492e85db048e149c07482ac80eb27c4400876b0fee3fdc43f89db00f227f4982807505d247e44fd40798672273420c89fb03d653bc05289c72096278a03ac9cd064a01d420389da80eb1dac43f89fd264e0eb44de40678ff203940f5405f86061acc4f2870f0d620d34295921b0f4a1dac4f883db019e10cc4ed8631083d00b603382f705da00b402f830101a20ed428e84df09a613745178a33144e1c0c31a837507fa284c18984ab10fa21fc440808d14521dac0b9800914622894166838306ca01d4602400982de140c1ed800909121efa03ac62307a5019e176802d01a226f202fc02d01a20bb44de802d05da0bdc5198a27102e00b4176805f14622854282831b01a20d5426984dd0f2a3fdc0b9818303022f445f780a501fa183417192ef0f9a47a4166929880bf00b417682f71466289c132819b059600b406882ed17de24ec50a402d80be00b406f8ae080bf00b417b8aec805b0bdc03a8ac300be0bdc03a8b5d01a227f41958b2f09c613844278b1100ce2de4147828d00f22dec48694ed0082000c0af802c80f3034417b89fd16ba134c5ff889300fa2d42033c2f706021b54879814f1501017e176830105ee01d427080790102023c561805f06921b3202fc2f7060203445ae8ac325061e847fb8795076a2c445c68317128e407c5a88b7b00be08cc14b806706260a2c096816881030bdc03a807909c2020c0408b2f06922b0a041c30101a20bdc5ae92830f421e541da84d309ba2c445c68317128e05cc5a88b7b00be0b2c14b82cf051a3e92040c301076a04d415482f716ba4a0c3d08c91033608dc5bd830f197d01e606882f713fa01d618080df076a4fe45918ab700d3054c53a4067851e000a02fc2cd02f9015602a805f012a019a02fca73087a01a402f83b480d32d14068805513de0eb451280cf054e0bcc0ca86b10d8a2d1c5a68b2105022c0c55a81c9089a067c16f86850c322f144ff8e3480bf017c033cb4516a20eb406f8a2480bf2d14033806900be2c82034c055075a289406889ef00d22d1c6ba8981071501a602a83ad144a486c3d187c705ea06e45818985169a0b94a67406780aa0eb451280cf025e2d3402f8b21032202cc5a381b91605017e02a83091569015e90d81350f462ef482c84cf092d015602a806714e5015602a83b501a227bc5a78ab500ae2d3459083ad144a146c90d8b030f420afc539405580be01545a88b4f01a227bc362840316421e845a283ad28ba2892033cab5004a2b7a032cfbf054e3f7a02fc3ad144a03444f78b4f156a2d1ca768b03063a015c5a692e310d63fcc99780fd00be25bc590945d1689017e06889ef169e141418d8057169a2d1c97188750eda060c05294ed16064cbc07e8ab511f229cc16f88ca80af024c02a8b510d620ed43598b21058a04d4014816101a227bc5a78505063601545a886b316421ac41da921b0f423fdc3898665065614ac09a91d101fa2ad416286fd0abe04bc4f486af0be64c3c1f08b0280ab0eb44c88a24807b) (q (ReplayFast.packedGroup 6 0x5ec1b2836916ce2b0c3118e0100620ed40008015018e025c00f814108a2012c0574015805e0e4c134801503ad00c60018013005a033c0c781b5095626045888e23165e0d2406e4027805e000c0108055004a18b4016801305ea00fc1668041076a009c1b28367006201142558b6515720124782886b1fe651745718b25291a011a024c003005e12ac01680cf147e1b5c36d8049015a472c7124049831e03745e28349164a0ac409a825f18b64022022c02d019e063c7118ebb01ba04d40248fc5000600bc51f81d9008a070c5924049805e41b2022c02f000628fc0ec866b03862cb2018c003005a033c297812d02b2064c3d087a30f2a3fdc82c93390006004c5b28a77187e3c145e88ab9014a199451f860d2b21009e166802d019e0074021803102be266a00ec2cd031e44548fe801d0142009c03b80988063000c25582cd004200b40678e131bfa02b409a8c791c061cd444d8e2923b618cc6b181e500620cd43db4041805e008402a803f059a009417a802d019e063c00080070022010403f843701320f641c08189177a010c7098d6300b22a0c0544041859a001c000802d019e063c1b386bb044a01041618e2324820372020c003005e0d9c0c78001059a0044003802d019e1aec11294cd0586490406e8e2b147e1b6c0ec82df1c1500fe0178003004a0bd40108055002600b4153804106260c7c1da8023000e00445b28b2506361414a2e8ab90f421e540c180a503d21082012c021001a0152010c013005a03ac3268013005a033c29788b125ee0ba440487a92505004e01680d1008a03444ed80d10042004c01f80548027000c0108013048e00b4067800d0e6a0092019c02f000602c41da4025805e000c0f08e331fba30c4189803300020ed2010c63100421934017801303c20a9c001824700723f2418980070769004e0178049009a0ce4068818f009e015401f863100260bd44fd86150a02273411189c7004a420c05a805313ca26bc60690a30656024c82580b713c61c440fb8ff700cd014e0178003076a03440168049009e01540268339007e18c400982f5139a009468f89e5259e51dc4d780b301b6278a027c0d100a6013c4e6405381a2271a027c003009a088c02783b501a201240068339011a52344f281ff130206cc4f9404f805e000c0688049059a02544fd804d0e1200b402e800713e6271c27e86c513ca51743d08ff7104e4b944f189cd062a49d2026c0d113b50126068815c808b037c4fe4043854e388a020c02f03c200e201fc02d019e14bc03a92f6807b000c1238064805b00b406889f0807700a41668365010e31940e8821c805b00b455b4037862600e201ac02f002100b601680550156140c49380351be22d6c04083250862183430c866515c2101c5ae80370f2a1fdc60e889f27aa0fec1fc82eb160a133c1ee803b104a20ac2148b530b6e04041ab911d019a15a201bd4d316b900d601680551be22d6c17a8b5d0156140c67b887d0f2a24649ea8b0501fa24f453a402d80060034016803505ea188c1928b5d010e2d4c5708a75237a054c0e58bce806b000c017802d059a00343a58b5b0636141404e8b5325ca4cbca76887501fa2c143b68183014a00d45918981076a001c11f81cb14e900d618e82d5013e4c8a016c00d005a00d401782a703b600dc1da801104a200e608a8002806f121c978402d800600341538001076a0c4c01a8114801f00bc153800f005a026a007ce01054e30f42378035001d00360178029001900be36a8003875a000a006c283000a0784006402d803601fa00cc0190072076c0228026803301b403d401780fe00fc016801700320f8c0c4803729220a7c0718905164d00b60168c38801f00b40074029805a109a00cc02d240d005e0168416802700b439f4005805a0ad2001c0d1000a000c0098325011e101c5744013957e000e0028013002e000c1da86b1021d000e0168017026e0b2c1438487003210f400192f1009e057c0358d3d09d2028a00cc02d026e0b2c0e280bf007a2b0a00bc02d026e2ffc024843d0bc21ad41da8043002e0d442e981d5011a0c3200bcbff084a050c02a82cb0102183419186650336111c021815d015603ac00b81071609004e0028a2f137a066c1658a1517fe1094040805517de18343cc87f9058e289a002c04d002628bc5188df1144a0a0c0028a33058a1ac41ef86b3082201f405c815f00d6103c02b40059be22894002802f003202940148c3e8033289c6f88a25142a01040b28053143653b4514809d0032463a029c16b02ca284c5f8904b010a022437840418c6a0ed43958df1144a2854020809d145253b450d82e306b6284a020c29725e2075c7d080630b8a016a017c3b5054e0b34513807d052e4bc40af8d9d00d6103cad640059be2289450a8001144e00bc15382cd00fa056c0118159000a287c514949f29da21f450d87951fee30fc5e88f05014a18343329591142500be0168df1144a289c31a852d05060ad40038029187e029403783d906160e040c4842d29222004053830f145100a61328a26802701045bb801302ea2d6c5bd80cf058a1ac43598e2d005e055c0144041809a010439580df011e2b8455b8053076a4fe40348b2280a714c4197800101fe0fa45a9860d29da2c1417186771e0a29d43328c42808301346f880550082014c5ac8abf011e) (ReplayFast.packedGroup 4 0x6017800f000a001c00c801700021d2c518802903e63f52000c02f001e006400087190e0e001c008832507ea53640048349142d002601786590d4609a42d1807e800b00bc00780d1137a00145128df1146228cc1da85290e06289c50980d5205e18d450a87931102002444f93d5028a004c50d4005800600bc1da8005059a091c18981e100c900160178003001e0a0c51983b50a5203444de816f0e060064002874b002a28a427f844709560074318882910fa20343ae83d9142a3804311866508ce10da00ec003001e0ed400c8015145212ac8a18a26802b00ec0b280148037000c0078a31077226f200cc02f03c2000c00d80350031006e001800f075a28a418f8038803300dc1da4017801e285200ac2cd00520d94a3982410901004e07e893c801f00bc009817b005a063c01080250c5a037c02a8283004e1d2c00a801b076a008c00082310f421e5456186231c020a9c008800f171a02bc0308a6d24c600ac00b80188037000c017802d06260a5c01e801b054e3e6a00ac003005e0094013874b0042015401680df019e0b3400a801d0086384c60c801f076a12ac5b38087007647cc028401f805e004c01680cf0a5e05c400080070022026421b8b6707020f6427f84590fe50056017802100aa0b3401280270e96004c01680df0c5a))) (q (ReplayFast.packedGroup 2 0xce4068835508322852002c00f142d00060078a3301a226f40008359144a140c5138a13205e285450b887d0f2a1fdc44f933b124a286a000c003001e000400280d1137a05bc5198703059a008c1238a271426287c8178635065a21f443f80171fee215450b901d0ca6286c306901f062e0b2413080791461) (q (ReplayFast.packedGroup 1 0x28a4a768a1b003602948258a128003000c0078a27000e0004002833901a226f417a8387033e00a450d800b006628a43628281143d001e0078001000a) (ReplayFast.packedGroup 0 0x75a003c003800501a226f40008a31001a005c1538019013a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38301 : (runProg 6 (evenMask 217) (s38301,get4 s38301 0) p38301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h40 h56 h64 h76 h80 h96 h103 h108 h120 h123
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u8 Z1211 8) 24) 56)
  have u22 := (R u56 (R u24 (R u8 Z1217 8) 24) 56)
  have u20 := (R u56 (R u24 (R u8 Z1220 8) 24) 56)
  have u32 := (R u56 (R u24 (R u8 Z1221 8) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s38301 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,Z5162,Z1018,Z1018⟩,⟨Z1953,Z6102,Z1953,Z1953⟩,⟨(R u113 Z2713 113),(R Z7087 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1330,(R (R (R Z5372 u20 20) u32 32) u96 96),Z1330,Z1330⟩,⟨(R Z2186 u108 108),Z6380,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2976,(R Z7274 u108 108),Z2976,Z2976⟩⟩,⟨⟨Z466,(R (R Z4428 u32 32) u96 96),Z466,Z466⟩,⟨(R u93 Z1490 93),(R (R Z5598 u32 32) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),(R Z6600 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7542 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4624 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1765,(R Z5794 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2517 113),(R Z6817 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3399,(R Z7744 u40 40),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5250 u103 103),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1973,Z6150,Z1973,Z1973⟩,⟨Z2779,Z7142,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4211 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1356,(R Z5434 u22 22),Z1356,Z1356⟩,⟨Z2233,Z6436,Z2233,Z2233⟩,⟨Z2995,(R Z7345 u40 40),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4516 u32 32) u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1533 93),(R (R Z5654 u32 32) u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2384 45),(R Z6636 u108 108),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3205,(R Z7590 u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u80 Z760 80),Z4671,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1820,Z5974,Z1820,Z1820⟩,⟨(R u113 Z2549 113),(R Z6857 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3462,(R Z7772 u40 40),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3769,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1145 u88 88),Z5310,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6204 u40 40),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2835 u120 120),Z7179,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4270 u20 20) u32 32) u96 96),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u123 Z1404 123),(R (R (R Z5462 u22 22) u32 32) u96 96),(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R Z2267 u12 12),Z6536,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u123 Z3042 123),(R Z7377 u108 108),(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4543 u32 32) u96 96),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5715 u32 32) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2435,Z6678,Z2435,Z2435⟩,⟨Z3291,(R Z7626 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R (R Z904 u20 20) u22 22),Z5071,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1850,Z6010,Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R Z6900 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3564,(R (R Z7798 u40 40) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z5341 u20 20) u32 32) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,Z6272,Z2151,Z2151⟩,⟨(R u123 (R u113 Z2934 113) 123),(R Z7241 u108 108),(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4334 u22 22),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1454,(R (R (R (R Z5534 u23 23) u32 32) u96 96) u103 103),Z1454,Z1454⟩,⟨(R u109 Z2320 109),(R Z6566 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3074 u59 59) u64 64),(R Z7514 u40 40),(R (R Z3074 u59 59) u64 64),(R (R Z3074 u59 59) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4584,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1736,(R (R Z5733 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u49 Z2493 49),Z6739,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3325,(R (R Z7711 u40 40) u64 64),Z3325,Z3325⟩⟩,⟨⟨Z936,(R Z5113 u23 23),Z936,Z936⟩,⟨Z1894,Z6062,Z1894,Z1894⟩,⟨Z2662,(R Z7010 u40 40),Z2662,Z2662⟩,⟨Z3639,(R (R Z7826 u64 64) u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3688,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1025,Z5176,Z1025,Z1025⟩,⟨Z1960,Z6118,Z1960,Z1960⟩,⟨(R u113 Z2726 113),Z7119,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4146 u32 32) u96 96),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1342,(R Z5380 u20 20),Z1342,Z1342⟩,⟨Z2191,Z6392,Z2191,Z2191⟩,⟨Z2983,(R Z7282 u64 64),Z2983,Z2983⟩⟩,⟨⟨Z479,Z4451,Z479,Z479⟩,⟨(R u93 Z1494 93),(R (R Z5602 u32 32) u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),(R Z6608 u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7547 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z714,(R Z4640 u103 103),Z714,Z714⟩,⟨Z1787,Z5816,Z1787,Z1787⟩,⟨(R u113 Z2521 113),Z6839,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3422,(R Z7749 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3738,Z35,Z35⟩,⟨(R u93 Z1082 93),(R (R Z5261 u32 32) u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1989,(R Z6168 u64 64),Z1989,Z1989⟩,⟨(R Z2783 u120 120),(R Z7148 u40 40),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u8 Z258 8),(R Z4223 u103 103),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1360,(R Z5441 u22 22),Z1360,Z1360⟩,⟨Z2244,Z6496,Z2244,Z2244⟩,⟨(R u123 Z3026 123),(R Z7354 u40 40),(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨Z505,(R (R (R Z4522 u32 32) u96 96) u103 103),Z505,Z505⟩,⟨(R Z1552 u96 96),(R (R Z5658 u32 32) u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2394 45),(R (R Z6650 u64 64) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3209,(R Z7597 u40 40),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4687,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1827,Z5986,Z1827,Z1827⟩,⟨(R u113 Z2553 113),(R (R Z6862 u40 40) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3467,(R Z7777 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3797,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1187,(R (R (R (R Z5316 u20 20) u22 22) u32 32) u96 96),Z1187,Z1187⟩,⟨(R u109 Z2110 109),Z6214,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2839 u103 103),Z7185,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u8 Z302 8),(R Z4280 u20 20),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1417,(R Z5474 u22 22),Z1417,Z1417⟩,⟨(R u45 Z2299 45),(R Z6541 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u123 Z3046 123),Z7383,(R u123 Z3046 123),(R u123 Z3046 123)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4548 u32 32) u96 96),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5719 u32 32) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6692,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3311 u120 120),Z7692,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R Z908 u22 22),(R Z5089 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1857,Z6018,Z1857,Z1857⟩,⟨(R u113 Z2604 113),(R Z6951 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3581,(R Z7803 u40 40),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),(R Z5350 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2158,(R Z6290 u64 64),Z2158,Z2158⟩,⟨Z2953,(R Z7256 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4351 u22 22),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u29 Z1468 29),(R (R (R Z5539 u23 23) u32 32) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R Z6572 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u123 Z3079 123),Z7525,(R u123 Z3079 123),(R u123 Z3079 123)⟩⟩,⟨⟨(R u76 Z605 76),Z4595,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1751,(R (R Z5738 u32 32) u96 96),Z1751,Z1751⟩,⟨(R u49 Z2505 49),Z6745,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3333,(R Z7722 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R Z960 u20 20),Z5132,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1920 u103 103),(R Z6070 u40 40),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2669,(R Z7017 u108 108),Z2669,Z2669⟩,⟨Z3647,(R Z7841 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1035,(R Z5196 u20 20),Z1035,Z1035⟩,⟨Z1964,Z6132,Z1964,Z1964⟩,⟨Z2742,Z7128,Z2742,Z2742⟩⟩,⟨⟨Z194,Z4156,Z194,Z194⟩,⟨Z1348,(R Z5400 u20 20),Z1348,Z1348⟩,⟨(R Z2210 u59 59),Z6414,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z2987,(R Z7313 u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z488 76),Z4474,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1498 93),(R (R Z5607 u32 32) u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),(R Z6616 u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3179 u64 64),(R Z7560 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4651,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1799,Z5890,Z1799,Z1799⟩,⟨(R u49 Z2525 49),(R Z6847 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3430,(R Z7758 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1127,(R (R Z5266 u32 32) u96 96),Z1127,Z1127⟩,⟨(R Z2000 u40 40),Z6180,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2787,(R (R Z7157 u64 64) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z283,Z4235,Z283,Z283⟩,⟨(R Z1383 u59 59),(R Z5448 u22 22),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2250,(R Z6508 u108 108),Z2250,Z2250⟩,⟨(R u123 Z3031 123),(R Z7363 u108 108),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z529,(R (R Z4527 u32 32) u96 96),Z529,Z529⟩,⟨(R u93 Z1590 93),Z5674,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2398 45),Z6656,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7604 u64 64),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4704,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1834,Z5994,Z1834,Z1834⟩,⟨(R u113 Z2557 113),Z6871,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,Z7783,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1194,(R (R Z5328 u20 20) u23 23),Z1194,Z1194⟩,⟨(R u109 Z2122 109),Z6240,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7208 u108 108),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z318,(R Z4296 u20 20),Z318,Z318⟩,⟨(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R Z5481 u22 22) u103 103),(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R (R Z1439 u12 12) u20 20) u32 32)⟩,⟨(R u45 Z2312 45),Z6546,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u123 Z3050 123),(R Z7394 u64 64),(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨Z554,(R (R Z4552 u32 32) u96 96),Z554,Z554⟩,⟨Z1712,(R (R Z5724 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u80 Z2470 80),(R Z6708 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R (R Z3315 u96 96) u120 120),Z7699,(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨Z923,(R Z5095 u22 22),Z923,Z923⟩,⟨(R Z1866 u108 108),Z6030,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2614 113),(R Z6991 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3587,(R Z7808 u40 40),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,(R (R (R Z5363 u20 20) u32 32) u96 96),Z1307,Z1307⟩,⟨Z2171,Z6364,Z2171,Z2171⟩,⟨Z2964,Z7262,Z2964,Z2964⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4378 u23 23) u32 32) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1476 29),(R Z5544 u23 23),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,Z6580,Z2329,Z2329⟩,⟨(R u123 Z3085 123),(R Z7532 u108 108),(R u123 Z3085 123),(R u123 Z3085 123)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4603,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1755,(R (R Z5744 u32 32) u96 96),Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R Z6778 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,(R Z7733 u40 40),Z3351,Z3351⟩⟩,⟨⟨Z970,(R (R (R Z5140 u32 32) u96 96) u103 103),Z970,Z970⟩,⟨Z1934,Z6080,Z1934,Z1934⟩,⟨(R Z2676 u120 120),(R Z7033 u64 64),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1039,(R Z5232 u23 23),Z1039,Z1039⟩,⟨Z1968,(R Z6139 u40 40),Z1968,Z1968⟩,⟨Z2769,(R Z7136 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z4172,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1352,(R (R (R (R Z5420 u22 22) u23 23) u32 32) u96 96),Z1352,Z1352⟩,⟨(R u123 Z2229 123),(R Z6424 u108 108),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z2991,(R Z7324 u40 40),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z497 76),Z4511,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1507 29),Z5633,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),(R Z6630 u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3196,(R Z7581 u108 108),Z3196,Z3196⟩⟩,⟨⟨Z750,Z4663,Z750,Z750⟩,⟨(R Z1814 u103 103),Z5962,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2529 49),Z6852,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3455,(R Z7767 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1141,Z5283,Z1141,Z1141⟩,⟨(R (R Z2077 u103 103) u120 120),Z6196,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2804,(R Z7169 u64 64),Z2804,Z2804⟩⟩,⟨⟨Z293,Z4248,Z293,Z293⟩,⟨(R u123 Z1395 123),(R (R (R Z5457 u22 22) u32 32) u96 96),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2259,Z6520,Z2259,Z2259⟩,⟨(R u123 Z3035 123),(R Z7369 u64 64),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4534 u32 32) u96 96),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1594 93),(R (R Z5710 u32 32) u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),(R Z6670 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u123 Z3244 123),(R (R Z7611 u40 40) u64 64),(R u123 Z3244 123),(R u123 Z3244 123)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4731,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1843 u40 40),(R Z6002 u108 108),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2576 49),(R Z6882 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3503,(R Z7790 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3833,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1198 u88 88),(R (R (R Z5332 u20 20) u23 23) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2138,Z6260,Z2138,Z2138⟩,⟨(R u123 (R u113 Z2921 113) 123),(R Z7220 u108 108),(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4326 u22 22) u32 32) u96 96),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u76 Z1447 76),(R Z5514 u23 23),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2316 109),Z6554,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3067,(R Z7494 u108 108),Z3067,Z3067⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4566,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1730,(R (R (R Z5729 u32 32) u96 96) u103 103),Z1730,Z1730⟩,⟨(R u80 Z2481 80),(R Z6724 u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3319,(R (R Z7705 u40 40) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z927,(R Z5101 u22 22),Z927,Z927⟩,⟨Z1871,Z6046,Z1871,Z1871⟩,⟨Z2628,(R Z7000 u64 64),Z2628,Z2628⟩,⟨Z3620,(R (R Z7816 u40 40) u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1323,(R (R (R Z5367 u20 20) u32 32) u96 96),Z1323,Z1323⟩,⟨Z2182,(R Z6372 u40 40),Z2182,Z2182⟩,⟨Z2970,(R Z7269 u40 40),Z2970,Z2970⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4392 u23 23) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1486 93),(R (R Z5559 u23 23) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z6588,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3093,(R Z7538 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4616,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1760,(R (R Z5751 u32 32) u96 96),Z1760,Z1760⟩,⟨(R u113 Z2513 113),Z6801,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3359,(R Z7740 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z985,(R (R Z5145 u32 32) u96 96),Z985,Z985⟩,⟨(R Z1947 u40 40),Z6090,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2680 u120 120),(R Z7046 u108 108),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3683,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1019,Z5163,Z1019,Z1019⟩,⟨Z1954,Z6106,Z1954,Z1954⟩,⟨(R u113 Z2714 113),(R Z7099 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z3942 u103 103),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1335,(R Z5375 u20 20),Z1335,Z1335⟩,⟨Z2187,Z6382,Z2187,Z2187⟩,⟨Z2978,(R Z7275 u108 108),Z2978,Z2978⟩⟩,⟨⟨Z469,Z4430,Z469,Z469⟩,⟨(R u93 Z1491 93),(R (R Z5599 u32 32) u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),(R (R Z6602 u40 40) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7543 u40 40),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4627 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1770,Z5799,Z1770,Z1770⟩,⟨(R u113 Z2518 113),Z6830,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3412,(R Z7745 u40 40),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),(R (R Z5258 u32 32) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1974,Z6154,Z1974,Z1974⟩,⟨Z2780,(R (R Z7145 u40 40) u108 108),Z2780,Z2780⟩⟩,⟨⟨Z244,(R (R Z4212 u32 32) u96 96),Z244,Z244⟩,⟨Z1357,(R (R Z5435 u22 22) u103 103),Z1357,Z1357⟩,⟨(R u123 Z2235 123),Z6440,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z2996,(R Z7346 u108 108),Z2996,Z2996⟩⟩,⟨⟨Z502,(R (R Z4519 u32 32) u96 96),Z502,Z502⟩,⟨(R u93 Z1534 93),(R (R (R Z5655 u32 32) u96 96) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),(R Z6638 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3206,Z7591,Z3206,Z3206⟩⟩,⟨⟨Z776,Z4675,Z776,Z776⟩,⟨Z1821,Z5976,Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R Z6858 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3463,(R Z7773 u40 40),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1146,Z5311,Z1146,Z1146⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6206 u108 108),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7180 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z298,(R (R (R Z4272 u20 20) u32 32) u96 96),Z298,Z298⟩,⟨(R u123 Z1406 123),(R (R (R Z5463 u22 22) u32 32) u96 96),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R Z2268 u12 12),(R Z6538 u40 40),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u123 Z3043 123),(R Z7379 u108 108),(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4544 u32 32) u96 96),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5716 u32 32) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6680,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3293,(R Z7631 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R (R Z5073 u20 20) u22 22),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1851,Z6012,Z1851,Z1851⟩,⟨(R u49 Z2591 49),(R Z6909 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3566,(R (R Z7799 u40 40) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1281 93),(R Z5342 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,Z6274,Z2152,Z2152⟩,⟨(R u113 Z2939 113),Z7242,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4336 u22 22),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u76 Z1455 76),(R (R (R Z5535 u23 23) u32 32) u96 96),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2321 109),(R Z6567 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3075 u59 59) u64 64),Z7516,(R (R Z3075 u59 59) u64 64),(R (R Z3075 u59 59) u64 64)⟩⟩,⟨⟨(R u76 Z599 76),Z4587,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1737,(R (R Z5735 u32 32) u96 96),Z1737,Z1737⟩,⟨(R u49 Z2494 49),(R Z6740 u40 40),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3327,(R Z7712 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R (R Z5116 u32 32) u96 96),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u109 Z1905 109),Z6064,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2663,(R Z7011 u40 40),Z2663,Z2663⟩,⟨Z3641,(R (R Z7829 u64 64) u108 108),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1029,Z5177,Z1029,Z1029⟩,⟨Z1961,Z6120,Z1961,Z1961⟩,⟨Z2731,(R Z7120 u40 40),Z2731,Z2731⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4147 u32 32) u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1343,(R Z5387 u20 20),Z1343,Z1343⟩,⟨Z2194,(R Z6400 u64 64),Z2194,Z2194⟩,⟨Z2984,(R Z7291 u64 64),Z2984,Z2984⟩⟩,⟨⟨(R Z481 u12 12),Z4452,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1495 93),(R (R Z5603 u32 32) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),(R Z6610 u40 40),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7551 u64 64) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z715,(R Z4643 u103 103),Z715,Z715⟩,⟨Z1788,(R Z5820 u103 103),Z1788,Z1788⟩,⟨Z2522,(R Z6840 u40 40),Z2522,Z2522⟩,⟨Z3424,(R Z7750 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),(R (R Z5262 u32 32) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1996,Z6170,Z1996,Z1996⟩,⟨(R Z2784 u120 120),(R Z7149 u40 40),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4224 u103 103),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1368,(R Z5442 u22 22),Z1368,Z1368⟩,⟨Z2245,Z6500,Z2245,Z2245⟩,⟨(R u123 Z3028 123),Z7356,(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨Z510,(R (R (R Z4523 u32 32) u96 96) u103 103),Z510,Z510⟩,⟨(R u29 Z1565 29),(R (R Z5660 u32 32) u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),(R (R Z6651 u64 64) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3211,(R Z7598 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4700,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1828,Z5988,Z1828,Z1828⟩,⟨(R u113 Z2554 113),(R Z6863 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3488,(R Z7778 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1190,(R (R Z5317 u20 20) u22 22),Z1190,Z1190⟩,⟨(R u109 Z2115 109),Z6216,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 Z2841 56),(R Z7187 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u8 Z304 8),(R Z4285 u20 20),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),(R Z5478 u22 22),(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨(R u45 Z2302 45),(R Z6542 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u123 Z3047 123),Z7385,(R u123 Z3047 123),(R u123 Z3047 123)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4549 u32 32) u96 96),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5720 u32 32) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6698 u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7696 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z920,(R Z5090 u22 22),Z920,Z920⟩,⟨Z1860,Z6020,Z1860,Z1860⟩,⟨(R u113 Z2605 113),(R Z6958 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3582,(R Z7804 u40 40),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5352 u20 20) u32 32) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,(R Z6292 u64 64),Z2159,Z2159⟩,⟨Z2958,(R Z7257 u40 40),Z2958,Z2958⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4363 u22 22),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u29 Z1469 29),(R (R (R Z5540 u23 23) u32 32) u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),(R Z6574 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u123 Z3080 123),Z7526,(R u123 Z3080 123),(R u123 Z3080 123)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4596,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1752,(R (R Z5740 u32 32) u96 96),Z1752,Z1752⟩,⟨(R u113 Z2506 113),(R Z6747 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3335,(R Z7726 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z967,Z5133,Z967,Z967⟩,⟨Z1924,(R Z6074 u108 108),Z1924,Z1924⟩,⟨Z2670,(R Z7019 u108 108),Z2670,Z2670⟩,⟨Z3649,(R Z7847 u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1036 u88 88),(R (R (R Z5197 u20 20) u32 32) u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1965,Z6134,Z1965,Z1965⟩,⟨(R u56 Z2745 56),(R Z7129 u40 40),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4160 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1349,(R Z5401 u20 20),Z1349,Z1349⟩,⟨(R Z2212 u59 59),Z6416,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z2988,Z7314,Z2988,Z2988⟩⟩,⟨⟨(R u76 Z489 76),Z4476,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1499 93),Z5611,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),(R Z6620 u40 40),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3181 u64 64),(R Z7563 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4652,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1800,(R Z5926 u108 108),Z1800,Z1800⟩,⟨(R u49 Z2526 49),(R Z6848 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3451,Z7760,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1131,(R (R Z5267 u32 32) u96 96),Z1131,Z1131⟩,⟨(R Z2001 u40 40),Z6184,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u56 Z2793 56),Z7159,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z290,Z4243,Z290,Z290⟩,⟨(R u123 Z1390 123),(R (R (R Z5454 u22 22) u32 32) u96 96),(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨Z2253,Z6512,Z2253,Z2253⟩,⟨(R u123 Z3032 123),Z7364,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z530,(R (R Z4528 u32 32) u96 96),Z530,Z530⟩,⟨(R u93 Z1591 93),Z5677,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z6658,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3235 u64 64),(R (R Z7605 u40 40) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4707,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1838,Z5996,Z1838,Z1838⟩,⟨(R u113 Z2558 113),(R Z6873 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3496,Z7784,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z87,Z3827,Z87,Z87⟩,⟨(R Z1195 u88 88),(R (R (R (R Z5329 u20 20) u23 23) u32 32) u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2128 109),Z6244,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z7209,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z340,(R (R Z4314 u22 22) u23 23),Z340,Z340⟩,⟨Z1441,(R (R Z5487 u22 22) u103 103),Z1441,Z1441⟩,⟨(R u109 Z2313 109),Z6548,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u123 Z3051 123),(R Z7396 u64 64),(R u123 Z3051 123),(R u123 Z3051 123)⟩⟩,⟨⟨Z555,Z4556,Z555,Z555⟩,⟨Z1723,(R (R (R Z5725 u32 32) u96 96) u103 103),Z1723,Z1723⟩,⟨(R u80 Z2471 80),Z6721,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7700,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z924,(R Z5096 u22 22),Z924,Z924⟩,⟨(R Z1868 u108 108),Z6034,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u123 (R u113 Z2615 113) 123),(R Z6993 u40 40),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,⟨Z3589,(R Z7809 u40 40),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3877,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1317,(R (R (R Z5364 u20 20) u32 32) u96 96),Z1317,Z1317⟩,⟨Z2172,Z6366,Z2172,Z2172⟩,⟨Z2965,(R Z7264 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4379 u23 23) u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1483 29),(R Z5545 u23 23),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z6582,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u123 Z3087 123),Z7533,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4604,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1756,(R (R Z5745 u32 32) u96 96),Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z6797,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,(R Z7734 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z979,(R (R Z5141 u32 32) u96 96),Z979,Z979⟩,⟨Z1943,Z6082,Z1943,Z1943⟩,⟨(R Z2677 u120 120),(R Z7035 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3726,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1040 u88 88),(R (R Z5236 u32 32) u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1969,(R Z6142 u108 108),Z1969,Z1969⟩,⟨Z2770,(R Z7137 u40 40),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),Z4184,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1353,(R (R Z5422 u22 22) u23 23),Z1353,Z1353⟩,⟨Z2230,Z6428,Z2230,Z2230⟩,⟨Z2992,(R Z7325 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4513 u32 32) u96 96),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1510 29),Z5635,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2381,(R Z6632 u108 108),Z2381,Z2381⟩,⟨Z3197,Z7582,Z3197,Z3197⟩⟩,⟨⟨(R u80 Z755 80),Z4664,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1815,Z5964,Z1815,Z1815⟩,⟨(R u49 Z2530 49),Z6853,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3456,(R (R Z7769 u40 40) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1142 u88 88),Z5284,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6198,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2828,(R Z7171 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R Z294 u72 72),Z4251,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u123 Z1396 123),(R (R (R Z5458 u22 22) u32 32) u96 96),(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R Z2264 u12 12),Z6524,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u123 Z3037 123),(R (R Z7370 u40 40) u108 108),(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4535 u32 32) u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1595 93),(R (R Z5711 u32 32) u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2421 109),(R Z6672 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3245,(R Z7612 u108 108),Z3245,Z3245⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4732,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1845,(R Z6004 u108 108),Z1845,Z1845⟩,⟨(R u49 Z2578 49),Z6892,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3505,(R Z7793 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3835,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1199 u88 88),(R (R Z5338 u20 20) u23 23),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2145,(R Z6262 u40 40),Z2145,Z2145⟩,⟨(R u113 Z2927 113),Z7221,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4327 u22 22) u32 32) u96 96),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1448,(R (R (R Z5521 u23 23) u32 32) u96 96),Z1448,Z1448⟩,⟨(R u109 Z2317 109),Z6556,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3068,Z7495,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z593 76),Z4568,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1733,(R (R (R Z5730 u32 32) u96 96) u103 103),Z1733,Z1733⟩,⟨(R Z2482 u108 108),(R Z6730 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3320,(R Z7706 u40 40),Z3320,Z3320⟩⟩,⟨⟨Z932,(R (R (R Z5104 u23 23) u32 32) u96 96),Z932,Z932⟩,⟨(R u45 Z1873 45),Z6050,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2633 56),(R Z7001 u40 40),(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3632,(R Z7818 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1327,(R (R (R Z5368 u20 20) u32 32) u96 96),Z1327,Z1327⟩,⟨(R Z2183 u108 108),(R Z6374 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2972,(R (R Z7271 u40 40) u64 64),Z2972,Z2972⟩⟩,⟨⟨Z455,(R Z4420 u23 23),Z455,Z455⟩,⟨(R u93 Z1487 93),(R (R Z5563 u23 23) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z6590,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3096,(R (R Z7539 u40 40) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z671,Z4619,Z671,Z671⟩,⟨Z1761,(R (R Z5752 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u113 Z2514 113),(R Z6805 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3392,(R (R Z7741 u40 40) u108 108),Z3392,Z3392⟩⟩,⟨⟨Z986,(R (R Z5146 u32 32) u96 96),Z986,Z986⟩,⟨(R Z1948 u40 40),Z6092,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2682 49),Z7047,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,Z5164,Z1023,Z1023⟩,⟨Z1956,Z6108,Z1956,Z1956⟩,⟨(R u113 Z2719 113),(R Z7100 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z175 76),Z4124,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1337,(R Z5376 u20 20),Z1337,Z1337⟩,⟨(R Z2188 u108 108),Z6386,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2979,(R (R Z7277 u64 64) u108 108),Z2979,Z2979⟩⟩,⟨⟨Z476,Z4432,Z476,Z476⟩,⟨(R u93 Z1492 93),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),(R (R Z6604 u40 40) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7545 u40 40) u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4628 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1782,Z5800,Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R Z6831 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3413,(R (R Z7747 u40 40) u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),(R (R Z5259 u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,Z6156,Z1975,Z1975⟩,⟨(R Z2781 u120 120),(R Z7146 u40 40),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z247,Z4216,Z247,Z247⟩,⟨Z1358,(R Z5436 u22 22),Z1358,Z1358⟩,⟨(R Z2237 u108 108),(R Z6446 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2997,Z7347,Z2997,Z2997⟩⟩,⟨⟨Z503,(R (R Z4520 u32 32) u96 96),Z503,Z503⟩,⟨(R u93 Z1535 93),(R (R Z5656 u32 32) u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),(R Z6640 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3207,Z7592,Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4676,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1822,Z5978,Z1822,Z1822⟩,⟨(R u113 Z2551 113),(R Z6859 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3464,(R (R Z7775 u40 40) u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z5313 u20 20) u22 22) u23 23),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2083,(R Z6208 u108 108),Z2083,Z2083⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7181 u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4274 u20 20),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1407,(R Z5464 u22 22),Z1407,Z1407⟩,⟨(R u45 Z2297 45),(R Z6539 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u123 Z3044 123),(R Z7380 u108 108),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4546 u32 32) u96 96),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5717 u32 32) u96 96) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6688 u64 64),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3296,Z7688,Z3296,Z3296⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z5074 u20 20) u23 23),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1854,Z6014,Z1854,Z1854⟩,⟨(R u113 Z2602 113),(R Z6924 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3574,(R (R Z7800 u40 40) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),(R Z5345 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z6280,Z2156,Z2156⟩,⟨Z2946,(R Z7247 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4340 u22 22) u103 103),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u76 Z1459 76),(R (R (R Z5536 u23 23) u32 32) u96 96),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2322 109),(R Z6568 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3077 u59 59) u64 64),(R Z7521 u64 64),(R (R Z3077 u59 59) u64 64),(R (R Z3077 u59 59) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4588,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1749,(R (R Z5736 u32 32) u96 96),Z1749,Z1749⟩,⟨(R u49 Z2496 49),(R Z6741 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3328,(R Z7714 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R (R Z5127 u32 32) u96 96),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u109 Z1906 109),Z6066,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2664,(R Z7013 u40 40),Z2664,Z2664⟩,⟨Z3642,(R (R Z7831 u64 64) u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1030,Z5192,Z1030,Z1030⟩,⟨Z1962,Z6126,Z1962,Z1962⟩,⟨Z2734,(R Z7121 u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z4148 u32 32) u96 96),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1344,(R (R Z5391 u20 20) u103 103),Z1344,Z1344⟩,⟨Z2198,Z6408,Z2198,Z2198⟩,⟨Z2985,Z7311,Z2985,Z2985⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4471 u32 32) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1496 93),(R (R Z5605 u32 32) u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),(R Z6612 u40 40),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7552,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z722,(R Z4644 u103 103),Z722,Z722⟩,⟨Z1789,Z5841,Z1789,Z1789⟩,⟨(R u49 Z2523 49),(R Z6841 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3427,(R (R Z7753 u64 64) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1088 93),(R (R Z5263 u32 32) u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1998 u40 40),Z6172,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2785,(R (R Z7151 u40 40) u64 64),Z2785,Z2785⟩⟩,⟨⟨Z281,Z4227,Z281,Z281⟩,⟨Z1381,(R (R (R Z5443 u22 22) u32 32) u96 96),Z1381,Z1381⟩,⟨Z2247,(R Z6502 u40 40),Z2247,Z2247⟩,⟨(R u123 Z3029 123),Z7357,(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨Z512,(R (R (R Z4524 u32 32) u96 96) u103 103),Z512,Z512⟩,⟨(R u29 Z1566 29),(R (R Z5661 u32 32) u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2396 45),(R (R Z6652 u64 64) u108 108),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R (R Z3232 u59 59) u64 64),Z7599,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z4702,(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1832,Z5990,Z1832,Z1832⟩,⟨(R u113 Z2555 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3489,(R Z7779 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1192,(R (R Z5318 u20 20) u22 22),Z1192,Z1192⟩,⟨(R u109 Z2116 109),Z6224,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7206,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4288 u20 20),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5479 u22 22),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2303 45),(R Z6543 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u123 Z3048 123),(R Z7387 u64 64),(R u123 Z3048 123),(R u123 Z3048 123)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4550 u32 32) u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5722 u32 32) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6700 u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨(R Z3313 u96 96),(R Z7697 u40 40),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨Z921,(R (R (R Z5091 u22 22) u32 32) u96 96),Z921,Z921⟩,⟨Z1863,(R Z6026 u64 64),Z1863,Z1863⟩,⟨(R u123 (R u113 Z2612 113) 123),(R Z6970 u64 64),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,⟨Z3585,(R Z7805 u40 40),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1299 93),(R Z5353 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2161,Z6360,Z2161,Z2161⟩,⟨Z2959,(R Z7258 u108 108),Z2959,Z2959⟩⟩,⟨⟨Z406,(R Z4364 u22 22),Z406,Z406⟩,⟨(R u29 Z1471 29),(R (R (R Z5541 u23 23) u32 32) u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),(R Z6576 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u123 Z3082 123),(R Z7530 u64 64),(R u123 Z3082 123),(R u123 Z3082 123)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4600,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1753,(R (R Z5741 u32 32) u96 96),Z1753,Z1753⟩,⟨(R u113 Z2507 113),Z6758,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3337,(R Z7729 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z968,(R (R Z5138 u32 32) u96 96),Z968,Z968⟩,⟨Z1930,(R Z6076 u108 108),Z1930,Z1930⟩,⟨Z2674,(R (R Z7021 u64 64) u108 108),Z2674,Z2674⟩,⟨Z3651,(R Z7850 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1037 u88 88),(R (R (R Z5211 u22 22) u32 32) u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1966,Z6136,Z1966,Z1966⟩,⟨(R u56 Z2748 56),(R Z7130 u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u1 Z201 1),Z4164,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1350,(R Z5402 u20 20),Z1350,Z1350⟩,⟨(R Z2214 u59 59),(R Z6418 u40 40),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z2989,(R Z7319 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z491,Z4487,Z491,Z491⟩,⟨Z1500,(R Z5625 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2363 109),(R (R Z6626 u40 40) u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3182 u64 64),(R Z7565 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4655,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1812 u103 103),Z5954,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2527 49),(R Z6849 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3452,(R Z7762 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1138,Z5278,Z1138,Z1138⟩,⟨(R Z2002 u40 40),Z6192,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u56 Z2795 56),(R Z7162 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z291,Z4244,Z291,Z291⟩,⟨(R u123 Z1393 123),(R (R (R Z5455 u22 22) u32 32) u96 96),(R u123 Z1393 123),(R u123 Z1393 123)⟩,⟨Z2254,Z6514,Z2254,Z2254⟩,⟨(R u123 Z3033 123),Z7365,(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨Z531,(R (R Z4531 u32 32) u96 96),Z531,Z531⟩,⟨(R u93 Z1592 93),(R (R Z5708 u32 32) u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2411 109),Z6660,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u123 Z3242 123),(R Z7606 u40 40),(R u123 Z3242 123),(R u123 Z3242 123)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4723,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1839 u40 40),(R Z5998 u40 40),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2574,(R Z6877 u64 64),Z2574,Z2574⟩,⟨Z3498,(R Z7786 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R Z1196 u88 88),(R (R Z5330 u20 20) u23 23),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2133,Z6252,Z2133,Z2133⟩,⟨Z2893,Z7218,Z2893,Z2893⟩⟩,⟨⟨Z343,(R (R Z4316 u22 22) u23 23),Z343,Z343⟩,⟨(R u76 Z1442 76),(R Z5492 u22 22),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2314 109),Z6550,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3052,Z7492,Z3052,Z3052⟩⟩,⟨⟨Z557,(R Z4560 u103 103),Z557,Z557⟩,⟨Z1725,(R (R (R Z5726 u32 32) u96 96) u103 103),Z1725,Z1725⟩,⟨(R u80 Z2476 80),Z6722,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3317,Z7702,Z3317,Z3317⟩⟩,⟨⟨Z925,(R Z5099 u22 22),Z925,Z925⟩,⟨(R Z1869 u108 108),Z6036,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u123 (R u113 Z2616 113) 123),(R Z6994 u108 108),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,⟨Z3591,(R (R Z7811 u40 40) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1321,(R (R (R (R Z5365 u20 20) u32 32) u96 96) u103 103),Z1321,Z1321⟩,⟨Z2179,Z6368,Z2179,Z2179⟩,⟨Z2968,(R (R Z7265 u40 40) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4380 u23 23) u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1484 93),(R Z5550 u23 23),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z6584,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3089,Z7534,Z3089,Z3089⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4612,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1758,(R (R Z5746 u32 32) u96 96),Z1758,Z1758⟩,⟨(R u113 Z2511 113),(R Z6798 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3355,Z7735,Z3355,Z3355⟩⟩,⟨⟨Z980,(R (R Z5142 u32 32) u96 96),Z980,Z980⟩,⟨(R Z1945 u40 40),Z6086,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2678,Z7044,Z2678,Z2678⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1041 u88 88),Z5244,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1971,Z6146,Z1971,Z1971⟩,⟨Z2777,(R Z7138 u108 108),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z232 65),Z4188,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1354,(R (R (R Z5432 u22 22) u32 32) u96 96),Z1354,Z1354⟩,⟨(R u123 Z2231 123),Z6430,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z2993,(R Z7331 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4514 u32 32) u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1531 93),Z5651,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,(R Z6633 u108 108),Z2382,Z2382⟩,⟨Z3198,(R Z7587 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u80 Z758 80),Z4667,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1817 u103 103),Z5966,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),(R Z6855 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3458,(R Z7770 u40 40),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1143 u88 88),(R Z5291 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6200,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2831,Z7174,Z2831,Z2831⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4254 u20 20) u22 22),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u123 Z1401 123),(R (R (R Z5459 u22 22) u32 32) u96 96),(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R Z2265 u12 12),(R Z6532 u64 64),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u123 Z3038 123),(R Z7371 u40 40),(R u123 Z3038 123),(R u123 Z3038 123)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4536 u32 32) u96 96),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1604 u96 96),(R (R Z5712 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u109 Z2424 109),Z6674,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u123 Z3254 123),(R (R Z7617 u64 64) u108 108),(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5062 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1847,Z6006,Z1847,Z1847⟩,⟨(R u49 Z2579 49),(R Z6893 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3506,(R Z7795 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3843,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1200,(R (R Z5339 u20 20) u23 23),Z1200,Z1200⟩,⟨Z2146,(R Z6264 u40 40),Z2146,Z2146⟩,⟨(R u113 Z2928 113),Z7239,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z4328 u22 22) u32 32) u96 96),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u76 Z1449 76),(R (R (R Z5532 u23 23) u32 32) u96 96),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2318 109),Z6560,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3072,(R Z7500 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u76 Z594 76),Z4572,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1734,(R (R (R Z5731 u32 32) u96 96) u103 103),Z1734,Z1734⟩,⟨(R u49 Z2490 49),Z6734,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3323,(R Z7707 u40 40),Z3323,Z3323⟩⟩,⟨⟨Z933,(R Z5106 u23 23),Z933,Z933⟩,⟨(R u45 Z1879 45),Z6052,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2645 56),(R Z7008 u64 64),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3633,(R Z7819 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1328,(R (R (R Z5370 u20 20) u32 32) u96 96),Z1328,Z1328⟩,⟨(R Z2184 u108 108),(R Z6376 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2973,(R Z7272 u108 108),Z2973,Z2973⟩⟩,⟨⟨Z459,(R (R Z4425 u32 32) u96 96),Z459,Z459⟩,⟨(R u93 Z1488 93),(R Z5585 u23 23),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),Z6592,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3104 u108 108),(R Z7540 u40 40),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R Z692 u16 16),Z4620,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1762,Z5771,Z1762,Z1762⟩,⟨(R u113 Z2515 113),(R Z6810 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3393,(R Z7742 u40 40),Z3393,Z3393⟩⟩,⟨⟨Z988,(R (R Z5147 u32 32) u96 96),Z988,Z988⟩,⟨(R Z1950 u40 40),(R Z6098 u64 64),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2687 49),(R Z7060 u40 40),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3686,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1024,(R Z5167 u103 103),Z1024,Z1024⟩,⟨Z1957,Z6114,Z1957,Z1957⟩,⟨(R u113 Z2720 113),Z7101,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z176 76),(R Z4132 u22 22),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1341,(R Z5379 u20 20),Z1341,Z1341⟩,⟨Z2189,Z6388,Z2189,Z2189⟩,⟨Z2982,Z7280,Z2982,Z2982⟩⟩,⟨⟨Z478,(R Z4440 u103 103),Z478,Z478⟩,⟨(R u93 Z1493 93),(R (R Z5601 u32 32) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),(R Z6606 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7546 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4632 u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1783,Z5801,Z1783,Z1783⟩,⟨(R u113 Z2520 113),(R Z6838 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3417,(R Z7748 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5260 u32 32) u96 96) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1976,(R Z6166 u64 64),Z1976,Z1976⟩,⟨(R Z2782 u120 120),(R Z7147 u40 40),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u8 Z249 8),Z4220,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1359,(R Z5438 u22 22),Z1359,Z1359⟩,⟨Z2243,(R Z6448 u64 64),Z2243,Z2243⟩,⟨Z2998,(R Z7352 u64 64),Z2998,Z2998⟩⟩,⟨⟨Z504,(R (R (R Z4521 u32 32) u96 96) u103 103),Z504,Z504⟩,⟨(R u93 Z1536 93),(R (R Z5657 u32 32) u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2393 45),(R Z6644 u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3208,(R Z7596 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u80 Z807 80),Z4683,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1826,Z5980,Z1826,Z1826⟩,⟨(R u113 Z2552 113),(R Z6860 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3465,(R Z7776 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1186,(R (R Z5314 u20 20) u22 22),Z1186,Z1186⟩,⟨(R u45 Z2084 45),Z6212,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7182,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z300,(R Z4276 u20 20),Z300,Z300⟩,⟨Z1413,(R Z5466 u22 22),Z1413,Z1413⟩,⟨(R u45 Z2298 45),(R Z6540 u40 40),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u123 Z3045 123),(R (R Z7382 u64 64) u108 108),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4547 u32 32) u96 96),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5718 u32 32) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6690,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3302,(R Z7689 u40 40),Z3302,Z3302⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5077 u20 20) u32 32) u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1856,Z6016,Z1856,Z1856⟩,⟨(R u123 (R u113 Z2603 113) 123),(R Z6931 u64 64),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,⟨Z3575,(R (R (R Z7802 u40 40) u64 64) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),(R Z5349 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,Z6284,Z2157,Z2157⟩,⟨Z2952,(R Z7249 u40 40),Z2952,Z2952⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4342 u22 22),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R Z1461 u96 96),(R (R (R Z5537 u23 23) u32 32) u96 96),(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u109 Z2323 109),(R Z6570 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3078 u64 64),(R Z7523 u40 40),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4592 u103 103),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1750,(R (R Z5737 u32 32) u96 96),Z1750,Z1750⟩,⟨(R u49 Z2498 49),Z6742,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3331,(R (R Z7717 u64 64) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z5129,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u109 Z1917 109),Z6068,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2668,(R (R Z7015 u40 40) u64 64),Z2668,Z2668⟩,⟨Z3644,(R Z7839 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1031,(R Z5195 u20 20),Z1031,Z1031⟩,⟨Z1963,Z6130,Z1963,Z1963⟩,⟨(R u56 Z2736 56),(R Z7127 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z190 u72 72),Z4152,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1347,(R Z5397 u20 20),Z1347,Z1347⟩,⟨Z2204,Z6412,Z2204,Z2204⟩,⟨Z2986,(R Z7312 u40 40),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4472 u32 32) u96 96),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1497 93),(R (R Z5606 u32 32) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),(R Z6614 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3158,Z7554,Z3158,Z3158⟩⟩,⟨⟨Z724,(R Z4648 u103 103),Z724,Z724⟩,⟨Z1791,Z5851,Z1791,Z1791⟩,⟨(R u49 Z2524 49),Z6842,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3428,Z7756,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1091,(R (R Z5265 u32 32) u96 96),Z1091,Z1091⟩,⟨(R Z1999 u40 40),Z6178,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2786 u120 120),(R Z7152 u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z282,Z4231,Z282,Z282⟩,⟨(R Z1382 u59 59),(R Z5445 u22 22),(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨Z2248,(R Z6504 u40 40),Z2248,Z2248⟩,⟨(R u123 Z3030 123),(R Z7361 u64 64),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨Z525,(R (R Z4525 u32 32) u96 96),Z525,Z525⟩,⟨(R u29 Z1569 29),(R (R Z5662 u32 32) u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2397 45),Z6654,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R (R Z3233 u59 59) u64 64),Z7602,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4703,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,Z5992,Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z6870,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3493,(R (R Z7781 u64 64) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,(R (R Z5320 u20 20) u22 22),Z1193,Z1193⟩,⟨(R u109 Z2121 109),(R Z6232 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7207 u40 40),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4292 u20 20),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u32 32),(R Z5480 u22 22),(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z1438 u12 12) u20 20) u32 32)⟩,⟨(R u45 Z2306 45),(R Z6544 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u123 Z3049 123),(R Z7391 u64 64),(R u123 Z3049 123),(R u123 Z3049 123)⟩⟩,⟨⟨Z550,(R (R Z4551 u32 32) u96 96),Z550,Z550⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5723 u32 32) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2469,(R Z6706 u64 64),Z2469,Z2469⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7698 u108 108),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z922,(R Z5093 u22 22),Z922,Z922⟩,⟨(R Z1865 u108 108),(R Z6028 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2613 113),(R Z6984 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3586,(R (R Z7807 u40 40) u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1304,(R (R Z5355 u20 20) u103 103),Z1304,Z1304⟩,⟨Z2170,Z6362,Z2170,Z2170⟩,⟨Z2962,Z7259,Z2962,Z2962⟩⟩,⟨⟨(R u1 Z408 1),(R Z4367 u22 22),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1472 29),(R (R Z5543 u23 23) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2328 109),Z6578,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u123 Z3083 123),(R Z7531 u40 40),(R u123 Z3083 123),(R u123 Z3083 123)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4602,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1754,(R (R Z5742 u32 32) u96 96),Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R Z6763 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3341,(R Z7731 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z969,(R (R Z5139 u32 32) u96 96),Z969,Z969⟩,⟨Z1931,Z6078,Z1931,Z1931⟩,⟨(R Z2675 u120 120),(R Z7026 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z5224 u23 23) u32 32) u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1967,(R Z6138 u40 40),Z1967,Z1967⟩,⟨Z2768,Z7131,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z4171,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1351,(R Z5415 u20 20),Z1351,Z1351⟩,⟨(R Z2215 u59 59),(R Z6420 u40 40),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨Z2990,Z7323,Z2990,Z2990⟩⟩,⟨⟨Z495,Z4507,Z495,Z495⟩,⟨(R u29 Z1506 29),(R Z5629 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),(R (R Z6628 u40 40) u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3195,Z7579,Z3195,Z3195⟩⟩,⟨⟨(R Z748 u16 16),Z4656,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1813 u103 103),Z5958,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2528 49),Z6850,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3454,(R Z7765 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1140,Z5282,Z1140,Z1140⟩,⟨Z2067,Z6194,Z2067,Z2067⟩,⟨Z2801,Z7167,Z2801,Z2801⟩⟩,⟨⟨Z292,Z4247,Z292,Z292⟩,⟨Z1394,(R (R (R (R Z5456 u22 22) u32 32) u96 96) u103 103),Z1394,Z1394⟩,⟨Z2256,Z6516,Z2256,Z2256⟩,⟨(R u123 Z3034 123),Z7367,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4532 u32 32) u96 96),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1593 93),(R (R (R Z5709 u32 32) u96 96) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),Z6664,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u123 Z3243 123),(R Z7607 u40 40),(R u123 Z3243 123),(R u123 Z3243 123)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4727,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1840 u40 40),(R Z6000 u40 40),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2575,(R Z6880 u64 64),Z2575,Z2575⟩,⟨Z3500,Z7788,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1197 u88 88),(R (R Z5331 u20 20) u23 23),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2136,Z6256,Z2136,Z2136⟩,⟨(R Z2916 u59 59),(R Z7219 u40 40),(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4325 u22 22) u32 32) u96 96),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1443,(R (R (R Z5510 u23 23) u32 32) u96 96),Z1443,Z1443⟩,⟨(R u109 Z2315 109),Z6552,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3066,(R Z7493 u40 40),Z3066,Z3066⟩⟩,⟨⟨Z564,Z4564,Z564,Z564⟩,⟨Z1729,(R (R (R Z5727 u32 32) u96 96) u103 103),Z1729,Z1729⟩,⟨(R u80 Z2477 80),(R Z6723 u40 40),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3318,(R Z7704 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z926,(R Z5100 u22 22),Z926,Z926⟩,⟨(R Z1870 u108 108),Z6038,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2617 113),Z6995,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3613,(R (R Z7814 u40 40) u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1322,(R (R (R Z5366 u20 20) u32 32) u96 96),Z1322,Z1322⟩,⟨Z2180,(R Z6370 u40 40),Z2180,Z2180⟩,⟨Z2969,(R Z7266 u40 40),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z446 65),(R Z4384 u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1485 93),(R (R Z5551 u23 23) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z6586,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3091,Z7536,Z3091,Z3091⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4615,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1759,(R (R Z5750 u32 32) u96 96),Z1759,Z1759⟩,⟨(R u113 Z2512 113),(R Z6799 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,Z7736,Z3357,Z3357⟩⟩,⟨⟨Z984,(R (R Z5143 u32 32) u96 96),Z984,Z984⟩,⟨(R Z1946 u40 40),Z6088,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2679 u120 120),(R Z7045 u40 40),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3730,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,(R (R Z5247 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1972,Z6148,Z1972,Z1972⟩,⟨Z2778,Z7139,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4210 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1355,(R Z5433 u22 22),Z1355,Z1355⟩,⟨(R u123 Z2232 123),Z6432,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z2994,Z7344,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4515 u32 32) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1532 93),(R (R Z5653 u32 32) u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),(R Z6634 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3199,(R Z7589 u40 40),Z3199,Z3199⟩⟩,⟨⟨(R u80 Z759 80),Z4668,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1818,Z5968,Z1818,Z1818⟩,⟨(R u49 Z2532 49),(R (R Z6856 u40 40) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3460,(R Z7771 u40 40),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1144 u88 88),Z5302,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6202 u40 40),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7175,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4266 u20 20),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u123 Z1402 123),(R (R (R Z5461 u22 22) u32 32) u96 96),(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R Z2266 u12 12),Z6534,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u123 Z3041 123),(R (R Z7376 u40 40) u64 64),(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4542 u32 32) u96 96),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1659,(R (R Z5714 u32 32) u96 96),Z1659,Z1659⟩,⟨(R Z2433 u103 103),Z6676,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3261,Z7620,Z3261,Z3261⟩⟩,⟨⟨Z883,Z5070,Z883,Z883⟩,⟨Z1848,Z6008,Z1848,Z1848⟩,⟨(R u49 Z2587 49),(R Z6894 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3521,(R (R Z7797 u40 40) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3847,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1254,(R Z5340 u20 20),Z1254,Z1254⟩,⟨Z2150,(R Z6268 u108 108),Z2150,Z2150⟩,⟨(R u123 (R u113 Z2933 113) 123),(R Z7240 u40 40),(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4332 u22 22),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u76 Z1453 76),(R (R (R Z5533 u23 23) u32 32) u96 96),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2319 109),(R Z6565 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3073 u59 59) u64 64),Z7513,(R (R Z3073 u59 59) u64 64),(R (R Z3073 u59 59) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4583,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1735,(R (R Z5732 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u49 Z2492 49),Z6738,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3324,(R Z7709 u40 40),Z3324,Z3324⟩⟩,⟨⟨Z934,(R Z5108 u23 23),Z934,Z934⟩,⟨(R u45 Z1886 45),Z6058,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2652 u20 20),(R (R Z7009 u40 40) u108 108),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3637,(R (R Z7822 u64 64) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨Z1329,(R (R (R Z5371 u20 20) u32 32) u96 96),Z1329,Z1329⟩,⟨(R Z2185 u108 108),Z6378,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2975,(R Z7273 u108 108),Z2975,Z2975⟩⟩,⟨⟨Z465,(R (R Z4427 u32 32) u96 96),Z465,Z465⟩,⟨(R u93 Z1489 93),(R (R Z5587 u32 32) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),(R Z6598 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3105,(R Z7541 u40 40),Z3105,Z3105⟩⟩,⟨⟨(R Z693 u16 16),(R Z4623 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1763,Z5788,Z1763,Z1763⟩,⟨(R u113 Z2516 113),(R Z6811 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3395,(R Z7743 u40 40),Z3395,Z3395⟩⟩,⟨⟨Z1017,Z5158,Z1017,Z1017⟩,⟨Z1951,(R Z6100 u64 64),Z1951,Z1951⟩,⟨(R u113 Z2708 113),(R Z7067 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38301 ok38301)
