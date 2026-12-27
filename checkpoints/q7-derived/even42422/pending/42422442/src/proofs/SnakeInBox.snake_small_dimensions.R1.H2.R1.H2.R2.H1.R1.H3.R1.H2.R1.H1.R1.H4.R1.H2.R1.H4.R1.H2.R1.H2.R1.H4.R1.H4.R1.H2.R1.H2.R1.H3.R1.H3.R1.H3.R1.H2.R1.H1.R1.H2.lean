import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s22527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214463942708) (lf 57349) (lf 57349)) (node (lf 64325255864371) (lf 1116991671687872542) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002017000365523092) (lf 1130494775464869902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9335178535360133824700) (lf 12349472824) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 9597722763) (lf 94560953008144) (lf 9597722763) (lf 9597722763)) (node (lf 1515701) (lf 1144031961552699432) (lf 1515701) (lf 1515701)) (node (lf 17047478486) (lf 1044949473161969744) (lf 17047478486) (lf 17047478486)) (lf 3506477)) (node (node (lf 1220745) (lf 1135019264605519888) (lf 1220745) (lf 1220745)) (node (lf 1614019) (lf 9371846805035894243374) (lf 1614019) (lf 1614019)) (node (lf 8389501005) (lf 90169349013516) (lf 8389501005) (lf 8389501005)) (lf 3416479)) (node (node (lf 90068884478223274941366282) (lf 918834384642424860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 9372062992111659581512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104664461525) (lf 7305658333195195957270) (lf 139104664461525) (lf 139104664461525)) (lf 109964249595934))) (node (node (node (lf 1335443) (lf 1135007172595253302) (lf 1335443) (lf 1335443)) (node (lf 134702591025317) (lf 136347495546910) (lf 134702591025317) (lf 134702591025317)) (node (lf 778333) (lf 10403102742) (lf 778333) (lf 778333)) (node (lf 1024121) (lf 114361557975096) (lf 1024121) (lf 1024121))) (node (node (lf 17043571204107) (lf 117653515780112) (lf 17043571204107) (lf 17043571204107)) (node (lf 2056381) (lf 9150395803058917769260) (lf 2056381) (lf 2056381)) (node (lf 1990851) (lf 1108016360619688046) (lf 1990851) (lf 1990851)) (lf 3391803)) (node (node (lf 10551960982613777399830) (lf 1144031961552699408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670170696942895236) (lf 9150548926545760272430) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1135037413527748780) (lf 8560226075896518934540) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 107214463729680)) (node (node (lf 130304007577771) (lf 138546787237916) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028331806795) (lf 9372081008709192351820) (lf 61028331806795) (lf 61028331806795)) (node (lf 136905775538359) (lf 8560036937906308562980) (lf 136905775538359) (lf 136905775538359)) (lf 107213926793256))) (node (node (node (lf 11074183301) (lf 116561319460942) (lf 11074183301) (lf 11074183301)) (node (lf 65424633258023) (lf 94564442800168) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056415) (lf 11141341222) (lf 2056415) (lf 2056415)) (node (lf 3358987) (lf 134154378182736) (lf 3358987) (lf 3358987))) (node (node (lf 1224988445433233416) (lf 1116987273641295888) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4094009373) (lf 954857684640317484) (lf 4094009373) (lf 4094009373)) (node (lf 15369543845) (lf 91268592222216) (lf 15369543845) (lf 15369543845)) (lf 3457359)) (node (node (lf 810742502000967812) (lf 6442696732) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874311) (lf 98962489589812) (lf 57729796874311) (lf 57729796874311)) (node (lf 909417) (lf 8560036925811680657422) (lf 909417) (lf 909417)) (lf 139651063988240)) (node (node (lf 11142328850567594852390) (lf 94560953106462) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510223439) (lf 9372081013107238862932) (lf 6510223439) (lf 6510223439)) (node (lf 9150697582724241866934) (lf 127554355527716) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 963864884029186092))) (node (node (node (lf 11208351879) (lf 1135024766928781398) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651925142) (lf 954875276826345512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241755165) (lf 16845832248) (lf 6241755165) (lf 6241755165)) (lf 3473695)) (node (node (lf 14295408773) (lf 98962489376784) (lf 14295408773) (lf 14295408773)) (node (lf 1564855) (lf 1144008871808598060) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 108860778528776) (lf 16577781927) (lf 16577781927)) (lf 3309923)) (node (node (lf 1035927981061849222) (lf 1144008871808172060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044945627757707400) (lf 954863183003811894) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727597867061) (lf 135249460641806) (lf 68727597867061) (lf 68727597867061)) (lf 6442999836)) (node (node (lf 8781505959233624260750) (lf 1144008871808172062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 16845438984) (lf 14430150867) (lf 14430150867)) (node (lf 136905574121656) (lf 8560118003799113007142) (lf 136905574121656) (lf 136905574121656)) (lf 954858789453594670)))) (node (node (node (node (lf 1106053) (lf 98962489499700) (lf 1106053) (lf 1106053)) (node (lf 64325255864341) (lf 100060793061406) (lf 64325255864341) (lf 64325255864341)) (node (lf 12617996332616565440534) (lf 936833944174329870) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310388959) (lf 1098979475960266808) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 24740152582149) (lf 5234720784) (lf 24740152582149) (lf 24740152582149)) (node (lf 516157) (lf 1135043453861691432) (lf 516157) (lf 516157)) (node (lf 1892581) (lf 16846258284) (lf 1892581) (lf 1892581)) (lf 3506479)) (node (node (lf 237595) (lf 6443089936) (lf 237595) (lf 237595)) (node (lf 1613893) (lf 9298077843139431333934) (lf 1613893) (lf 1613893)) (node (lf 139104127639757) (lf 6789149493632830849036) (lf 139104127639757) (lf 139104127639757)) (lf 3383707)) (node (node (lf 11745452171) (lf 1144014369366392860) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 1144026463994495052) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298276040563618513076) (lf 891809493309505558) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 117660831105054))) (node (node (node (lf 872488965) (lf 1135017070347386952) (lf 872488965) (lf 872488965)) (node (lf 9002857885867424759972) (lf 1144030862041055262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778323) (lf 828752501791981604) (lf 778323) (lf 778323)) (node (lf 3219847) (lf 134152767569976) (lf 3219847) (lf 3219847))) (node (node (lf 25840603750411) (lf 139646432690192) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056383) (lf 819749696624312364) (lf 2056383) (lf 2056383)) (node (lf 7315693637) (lf 792711608869699592) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 319523) (lf 1135043453861691408) (lf 319523) (lf 319523)) (node (lf 98531217785703672605851654) (lf 1135002771931267118) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449731119) (lf 6789077437138304417806) (lf 7449731119) (lf 7449731119)) (lf 13086867472)) (node (node (lf 130304007577765) (lf 1135023662652096540) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028197523471) (lf 1117010363385823310) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905775440087) (lf 1044931881579905060) (lf 136905775440087) (lf 136905775440087)) (lf 10939383848))) (node (node (node (lf 1543577607) (lf 136352529055822) (lf 1543577607) (lf 1543577607)) (node (lf 93696104730989123407855638) (lf 900815587817930792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 101166881374235) (lf 1728667) (lf 1728667)) (lf 3490065)) (node (node (lf 1543675923) (lf 819750793317302288) (lf 1543675923) (lf 1543675923)) (node (lf 1548461) (lf 1135001672419491884) (lf 1548461) (lf 1548461)) (node (lf 7449927719) (lf 936845488643768328) (lf 7449927719) (lf 7449927719)) (lf 3359063)) (node (node (lf 1368103) (lf 5234819100) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 963869282746941492) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726417) (lf 936845489046421518) (lf 7315726417) (lf 7315726417)) (lf 10939072540)) (node (node (lf 97318524510375) (lf 5234819102) (lf 97318524510375) (lf 97318524510375)) (node (lf 6510223437) (lf 9298276023513268551766) (lf 6510223437) (lf 6510223437)) (node (lf 8121147497) (lf 135250937036836) (lf 8121147497) (lf 8121147497)) (lf 107213927219244))) (node (node (node (lf 7305658333200028598407) (lf 138551552344160) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772813353) (lf 1135019264605519912) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353229) (lf 1071957876786708536) (lf 16980353229) (lf 16980353229)) (lf 3326245)) (node (node (lf 47830836371475) (lf 918834384642424848) (lf 47830836371475) (lf 47830836371475)) (node (lf 17114325175) (lf 6715425586424339398702) (lf 17114325175) (lf 17114325175)) (node (lf 108807751456828358694338600) (lf 134149546344456) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3285391)) (node (node (lf 57727112241189) (lf 963865983540641820) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 1135007169977778230) (lf 5302231115) (lf 5302231115)) (node (lf 112434676557187076642734132) (lf 90169885884436) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 138549404860444)) (node (node (lf 3691421747) (lf 95662746484766) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1130494775330652172) (lf 14430134419) (lf 14430134419)) (node (lf 2089211) (lf 107763280150566) (lf 2089211) (lf 2089211)) (lf 107214061436974)))) (node (node (node (node (lf 1597573) (lf 1135014320561684532) (lf 1597573) (lf 1597573)) (node (lf 93091568025198314593337364) (lf 112155421147166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068487) (lf 1130531059349127182) (lf 135804653068487) (lf 135804653068487)) (node (lf 1148555360443547838) (lf 936857585956028486) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 42334217805837) (lf 136347495137296) (lf 42334217805837) (lf 42334217805837)) (node (lf 516147) (lf 783720899605282860) (lf 516147) (lf 516147)) (node (lf 1876131) (lf 16846323828) (lf 1876131) (lf 1876131)) (lf 3473717)) (node (node (lf 1269899) (lf 963886874261880848) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 95663954706478) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127590573) (lf 11812306956) (lf 139104127590573) (lf 139104127590573)) (lf 13086457872)) (node (node (lf 59926403915789) (lf 963882476215304220) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 963882476886474828) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298276040562678857908) (lf 9002839852772854530070) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 136352529055774))) (node (node (node (lf 4630683653) (lf 963882476215304259) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 136347495694366) (lf 1499191) (lf 1499191)) (node (lf 104576584825608356753915930) (lf 11007123492) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3350935) (lf 108864805060676) (lf 3350935) (lf 3350935))) (node (node (lf 95667109314694) (lf 6442778640) (lf 95667109314694) (lf 95667109314694)) (node (lf 1400987) (lf 900814489917128748) (lf 1400987) (lf 1400987)) (node (lf 16443580645) (lf 6125057697579801018376) (lf 16443580645) (lf 16443580645)) (lf 3211591)) (node (node (lf 1400995) (lf 94560953024540) (lf 1400995) (lf 1400995)) (node (lf 963880284776317062) (lf 9372080992216517935150) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139654017663206) (lf 792723703900438542) (lf 139654017663206) (lf 139654017663206)) (lf 6442999824)) (node (node (lf 6936768500368374268044) (lf 1135024762163740700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929432590) (lf 138546787385422) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140204310421687) (lf 8707691955289546227748) (lf 140204310421687) (lf 140204310421687)) (lf 13087014952))) (node (node (node (lf 2617368583) (lf 139651063988302) (lf 2617368583) (lf 2617368583)) (node (lf 135802102669479) (lf 1135002771930857512) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1441947) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 14161436819) (lf 963865983540641808) (lf 14161436819) (lf 14161436819)) (node (lf 16980091053) (lf 9298113870836938735660) (lf 16980091053) (lf 16980091053)) (node (lf 16040927463) (lf 7674674271766769500168) (lf 16040927463) (lf 16040927463)) (lf 3391835)) (node (node (lf 88859811084653856798556166) (lf 138546786926620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614601) (lf 9298276004821570879540) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986913395) (lf 101164599672846) (lf 7986913395) (lf 7986913395)) (lf 100066497314844)) (node (node (lf 97318524477583) (lf 138546786926622) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750363153) (lf 9372081032898448162936) (lf 53331750363153) (lf 53331750363153)) (node (lf 66528306077753) (lf 882802295128490022) (lf 66528306077753) (lf 66528306077753)) (lf 1135001672419213347))) (node (node (node (lf 22541129293829) (lf 1135043458626453624) (lf 22541129293829) (lf 22541129293829)) (node (lf 11511308765289750364200) (lf 136347495546920) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6510338127) (lf 1130531062973005892) (lf 6510338127) (lf 6510338127)) (lf 3375401)) (node (node (lf 14429642899) (lf 1135007169977434128) (lf 14429642899) (lf 14429642899)) (node (lf 1548473) (lf 9297969756748374245422) (lf 1548473) (lf 1548473)) (node (lf 136355080093924) (lf 8559928838321111941132) (lf 136355080093924) (lf 136355080093924)) (lf 3277173)) (node (node (lf 31338833158153) (lf 1144009971319816220) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772246155) (lf 9372080996614564446262) (lf 15772246155) (lf 15772246155)) (node (lf 139104664576213) (lf 8781478922788425629716) (lf 139104664576213) (lf 139104664576213)) (lf 139651063988252)) (node (node (lf 12148170899) (lf 1116988373152940062) (lf 12148170899) (lf 12148170899)) (node (lf 12544200348022960848916) (lf 10403020812) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8389566573) (lf 127554489745446) (lf 8389566573) (lf 8389566573)) (lf 1135002774548742190)))) (node (node (node (node (lf 1597575) (lf 100066497658934) (lf 1597575) (lf 1597575)) (node (lf 99517816152213) (lf 1117004865827602462) (lf 99517816152213) (lf 99517816152213)) (node (lf 999917328870719638) (lf 10403086356) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8523849825) (lf 1107999869354557520) (lf 8523849825) (lf 8523849825))) (node (node (lf 112159649513604) (lf 100059182252048) (lf 112159649513604) (lf 112159649513604)) (node (lf 1564861) (lf 6715425585324827770924) (lf 1564861) (lf 1564861)) (node (lf 1892515) (lf 1130537662458789992) (lf 1892515) (lf 1892515)) (lf 3473719)) (node (node (lf 10478164998020038606860) (lf 1144030862041055248) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125908377247941) (lf 954858784957300782) (lf 125908377247941) (lf 125908377247941)) (node (lf 1135037413930598572) (lf 8560117989505461846028) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 94568939094032)) (node (node (lf 11068532865973856059404) (lf 1144026463994478620) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707800064226900869260) (lf 1135019264605683788) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826975031351) (lf 9076689879462610255894) (lf 69826975031351) (lf 69826975031351)) (lf 139648916504606))) (node (node (node (lf 13221568645) (lf 1135019269370642508) (lf 13221568645) (lf 13221568645)) (node (lf 31339772698647) (lf 1144050653250650142) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056413) (lf 828753594659684379) (lf 2056413) (lf 2056413)) (node (lf 3547567) (lf 8560226107782356140102) (lf 3547567) (lf 3547567))) (node (node (lf 9346855575561) (lf 918828887084204048) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548349) (lf 7896125292435443646508) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 8560027915313891016712) (lf 15906676933) (lf 15906676933)) (lf 3391821)) (node (node (lf 88255274378863047984037892) (lf 112155286552604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 9298059832039456702516) (lf 1646665) (lf 1646665)) (node (lf 139654017630382) (lf 792724803412082702) (lf 139654017630382) (lf 139654017630382)) (lf 138549404860432)) (node (node (lf 1433647) (lf 139646433230876) (lf 1433647) (lf 1433647)) (node (lf 44535523155985) (lf 1144052852273938510) (lf 44535523155985) (lf 44535523155985)) (node (lf 135805189939383) (lf 108862657576996) (lf 135805189939383) (lf 135805189939383)) (lf 783720904101576748))) (node (node (node (lf 9597689991) (lf 1144030862041055299) (lf 9597689991) (lf 9597689991)) (node (lf 135802505322663) (lf 1116992771199516712) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321693) (lf 138004682637422) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 46732801187861) (lf 1144009971319816208) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341879) (lf 9298122878036193493036) (lf 8523341879) (lf 8523341879)) (node (lf 16577847527) (lf 9002839845076273135624) (lf 16577847527) (lf 16577847527)) (lf 3375457)) (node (node (lf 127005875364007) (lf 963864884028997660) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595131529) (lf 7822338321638029361206) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577880243) (lf 108861181181966) (lf 16577880243) (lf 16577880243)) (lf 116553870237724)) (node (node (lf 131403384938639) (lf 963864884028997662) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027423944) (lf 747682759421771784) (lf 14027423944) (lf 14027423944)) (node (lf 136905641238713) (lf 1062946280223637542) (lf 136905641238713) (lf 136905641238713)) (lf 1144008874291871788))) (node (node (node (lf 13490004103) (lf 1144052852273938499) (lf 13490004103) (lf 13490004103)) (node (lf 136901614297269) (lf 1135023662652096552) (lf 136901614297269) (lf 136901614297269)) (node (lf 6376054815) (lf 16845946950) (lf 6376054815) (lf 6376054815)) (lf 3375405)) (node (node (lf 963870385950048390) (lf 112155421147152) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 565315) (lf 819750796135940142) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 6125057699778824273932) (lf 16040943787) (lf 16040943787)) (lf 3187075)) (node (node (lf 10920940896786378440740) (lf 98962489376796) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535388872717) (lf 1117002666804510792) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104933028021) (lf 90170020102166) (lf 139104933028021) (lf 139104933028021)) (lf 107214061027358)) (node (node (lf 8929043885775664726162) (lf 98961281417246) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364932) (lf 1107970729880502284) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1139548161054703836) (lf 135251071254566) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 1144009971319988270))))) (node (node (node (node (node (lf 286727) (lf 963869282075697204) (lf 286727) (lf 286727)) (node (lf 29140480991253) (lf 1135006070465789982) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653250196) (lf 828747553117241358) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089087) (lf 1044936280431722552) (lf 2089087) (lf 2089087))) (node (node (lf 7453250302387237781643) (lf 95660598853648) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16711622837) (lf 136347495694376) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401457348688) (lf 15570526312) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359023)) (node (node (lf 1515669) (lf 1144026463994478608) (lf 1515669) (lf 1515669)) (node (lf 1630403) (lf 7822338317239982850094) (lf 1630403) (lf 1630403)) (node (lf 8389500973) (lf 8707601870102859120652) (lf 8389500973) (lf 8389500973)) (lf 3506557)) (node (node (lf 11745468587) (lf 100062001020956) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323595) (lf 9372081006510169096264) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104664461493) (lf 91269531746326) (lf 139104664461493) (lf 139104664461493)) (lf 5235040286))) (node (node (node (lf 1597587) (lf 1144014371850010678) (lf 1597587) (lf 1597587)) (node (lf 134702859460757) (lf 138546787237918) (lf 134702859460757) (lf 134702859460757)) (node (lf 761939) (lf 747687708499165220) (lf 761939) (lf 761939)) (node (lf 1024097) (lf 8560226100085774745656) (lf 1024097) (lf 1024097))) (node (node (lf 25840603766799) (lf 6442696720) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564851) (lf 9297969755648862617644) (lf 1564851) (lf 1564851)) (node (lf 1990819) (lf 792710509358055432) (lf 1990819) (lf 1990819)) (lf 3440955)) (node (node (lf 10551960982613777399822) (lf 136347495694352) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172895966150788) (lf 9298122879135705120814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 9002947933666353479692) (lf 1957999) (lf 1957999)) (lf 100066497314832)) (node (node (lf 130303739125901) (lf 139646433083420) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028331806791) (lf 116554675683406) (lf 61028331806791) (lf 61028331806791)) (node (lf 140204444672231) (lf 8707610890496253411364) (lf 140204444672231) (lf 140204444672231)) (lf 95668450738216))) (node (node (node (lf 13221798021) (lf 117653516173379) (lf 13221798021) (lf 13221798021)) (node (lf 65424633159703) (lf 1116987273641295912) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 1044926383417786406) (lf 1826971) (lf 1826971)) (lf 3375377)) (node (node (lf 1225023080250851340) (lf 1135001672419213328) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8389107757) (lf 963864884029276204) (lf 8389107757) (lf 8389107757)) (node (lf 7449944167) (lf 8560036922513145774088) (lf 7449944167) (lf 7449944167)) (lf 3539279)) (node (node (lf 1026919682631049378) (lf 136347495153692) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453641) (lf 1144013269854961716) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944145) (lf 8707610878401625505806) (lf 7449944145) (lf 7449944145)) (lf 10938990620)) (node (node (lf 11142328842320922066958) (lf 95660598951966) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 53331750412305) (lf 1117010363385905238) (lf 53331750412305) (lf 53331750412305)) (node (lf 9372063017957162926262) (lf 129753378816036) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 94564442800163))) (node (node (node (lf 13355835527) (lf 136350381572192) (lf 13355835527) (lf 13355835527)) (node (lf 9076626847213796245654) (lf 963882476215304232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369885) (lf 1044936279022436408) (lf 8389369885) (lf 8389369885)) (lf 3490079)) (node (node (lf 14295670933) (lf 1116991671687872528) (lf 14295670933) (lf 14295670933)) (node (lf 1564847) (lf 9298276000423524368428) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 114358336749576) (lf 15503777959) (lf 15503777959)) (lf 3178857)) (node (node (lf 8486322024707295297670) (lf 810743593928343580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249747592) (lf 963870382258569270) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66528305913909) (lf 792723704303091732) (lf 66528305913909) (lf 66528305913909)) (lf 13087014940)) (node (node (lf 11879702701) (lf 810743593928343582) (lf 11879702701) (lf 11879702701)) (node (lf 16309199059) (lf 1044920334828765192) (lf 16309199059) (lf 16309199059)) (node (lf 1024123) (lf 8707691956389057855526) (lf 1024123) (lf 1024123)) (lf 95663954444323)))) (node (node (node (node (lf 1138821) (lf 107214464090164) (lf 1138821) (lf 1138821)) (node (lf 64324987297813) (lf 100062001020958) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672278) (lf 936826796073680910) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310257855) (lf 1107986675215024184) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 24740957921293) (lf 116553869918224) (lf 24740957921293) (lf 24740957921293)) (node (lf 499763) (lf 1144050653250650152) (lf 499763) (lf 499763)) (node (lf 1925349) (lf 15973179502) (lf 1925349) (lf 1925349)) (lf 3375413)) (node (node (lf 253979) (lf 136347495546896) (lf 253979) (lf 253979)) (node (lf 46734412161093) (lf 9371864819434403758126) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104127639725) (lf 91268860657676) (lf 139104127639725) (lf 139104127639725)) (lf 3506559)) (node (node (lf 15772016811) (lf 109957605818396) (lf 15772016811) (lf 15772016811)) (node (lf 130306960662733) (lf 954875277631717452) (lf 130306960662733) (lf 130306960662733)) (node (lf 9298276040563618382004) (lf 936845489583292438) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 10939531294))) (node (node (node (lf 2483101701) (lf 1144024269602144328) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424759956) (lf 1117010363385823262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778315) (lf 1130504672546062372) (lf 778315) (lf 778315)) (node (lf 3227907) (lf 8707908139066776682552) (lf 3227907) (lf 3227907))) (node (node (lf 43433863667727) (lf 5234819088) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466539) (lf 9150404810258172526636) (lf 1466539) (lf 1466539)) (node (lf 7852564549) (lf 6789041405042750504968) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 352291) (lf 1144050653250650128) (lf 352291) (lf 352291)) (node (lf 98531217821732469624815622) (lf 1144009971320225838) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076637231) (lf 7305586271203111387150) (lf 61030076637231) (lf 61030076637231)) (lf 116559171977232)) (node (node (lf 103915728511117) (lf 1144030862041055260) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 1135024762163740750) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905775440055) (lf 1062946280089419812) (lf 136905775440055) (lf 136905775440055)) (lf 6442778659))) (node (node (node (lf 2617319431) (lf 138549404860494) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730988573316399126) (lf 963865983540641832) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056395) (lf 138001864065092) (lf 2056395) (lf 2056395)) (lf 3522833)) (node (node (lf 5570207763) (lf 918829986595848208) (lf 5570207763) (lf 5570207763)) (node (lf 2072765) (lf 1144008871808450604) (lf 2072765) (lf 2072765)) (node (lf 7986798663) (lf 11812274184) (lf 7986798663) (lf 7986798663)) (lf 3424599)) (node (node (lf 30239724216359) (lf 117653515862044) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 1116991671688233012) (lf 57729259970569) (lf 57729259970569)) (node (lf 893009) (lf 11812323342) (lf 893009) (lf 893009)) (lf 94568939094044)) (node (node (lf 97318524510351) (lf 117653515862046) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750395921) (lf 1135043453861691488) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147449) (lf 8707908128071660404772) (lf 8121147449) (lf 8121147449)) (lf 1116987276527599660))) (node (node (node (lf 1122313) (lf 139648916504672) (lf 1122313) (lf 1122313)) (node (lf 66524279136309) (lf 116553870327848) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553297895628) (lf 1130517868833275972) (lf 138553297895628) (lf 138553297895628)) (lf 3162407)) (node (node (lf 47832447049751) (lf 100060793061392) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325167) (lf 7896017207143898185774) (lf 17114325167) (lf 17114325167)) (node (lf 136904835915977) (lf 8707908112678497615880) (lf 136904835915977) (lf 136904835915977)) (lf 3408241)) (node (node (lf 31338833174537) (lf 95663954444316) (lf 31338833174537) (lf 31338833174537)) (node (lf 7181279307) (lf 1144014369366736950) (lf 7181279307) (lf 7181279307)) (node (lf 139104933028083) (lf 6789149498030877360148) (lf 139104933028083) (lf 139104933028083)) (lf 138546787147804)) (node (node (lf 3691405331) (lf 954858784151683102) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 828747552983023628) (lf 1744981) (lf 1744981)) (node (lf 2056435) (lf 108862791794726) (lf 2056435) (lf 2056435)) (lf 1116988376039227438)))) (node (node (node (node (lf 1138823) (lf 1144013272338382900) (lf 1138823) (lf 1138823)) (node (lf 93091568025196665124454420) (lf 954875276826345502) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 1098963530759962638) (lf 122609976533143) (lf 122609976533143)) (node (lf 1148555359906676926) (lf 13288996934) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 112711552835723) (lf 138546786828304) (lf 112711552835723) (lf 112711552835723)) (node (lf 516139) (lf 9150368781461153497132) (lf 516139) (lf 516139)) (node (lf 1925351) (lf 16846340214) (lf 1925351) (lf 1925351)) (lf 3506485)) (node (node (lf 10478020865789331144716) (lf 116554675683344) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 117111747322053) (lf 1116988373153202222) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307497500845) (lf 1062946278478807052) (lf 130307497500845) (lf 130307497500845)) (lf 10938990608)) (node (node (lf 11068316684945203691532) (lf 112156629106716) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130306960629901) (lf 9150548943038434689100) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023543) (lf 8560181045397803286550) (lf 2023543) (lf 2023543)) (lf 138549404860446))) (node (node (node (lf 4630814725) (lf 112163273048140) (lf 4630814725) (lf 4630814725)) (node (lf 31339772796967) (lf 138546787385374) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827037) (lf 16845668388) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 114362363281476) (lf 3449251) (lf 3449251))) (node (node (lf 11678113930) (lf 136347495235600) (lf 11678113930) (lf 11678113930)) (node (lf 2056363) (lf 9298059827641410191404) (lf 2056363) (lf 2056363)) (node (lf 15638241477) (lf 792723703497785352) (lf 15638241477) (lf 15638241477)) (lf 3260743)) (node (node (lf 1466531) (lf 95660598870044) (lf 1466531) (lf 1466531)) (node (lf 1035937878814244998) (lf 7896026217641687826484) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1144045712696983726) (lf 6789140487533087719438) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 13087014928)) (node (node (lf 8707709976289488486564) (lf 1144031961552699420) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 139646433230926) (lf 1712209) (lf 1712209)) (node (lf 140204310323415) (lf 8781478931584518651940) (lf 140204310323415) (lf 140204310323415)) (lf 138549404860456))) (node (node (node (lf 4764852231) (lf 963886874261880899) (lf 4764852231) (lf 4764852231)) (node (lf 100617327796375) (lf 98962489376808) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 2056368) (lf 6510321749) (lf 6510321749)) (lf 3440925)) (node (node (lf 7748434236364146507923) (lf 95663954444304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 9371900847131911159852) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 101164197019656) (lf 16577798375) (lf 16577798375)) (lf 3473755)) (node (node (lf 88859811120682653817520134) (lf 139646432772124) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147913) (lf 9372080995515052818484) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577896691) (lf 8560117990604973473806) (lf 16577896691) (lf 16577896691)) (lf 100060054863900)) (node (node (lf 131403519221927) (lf 139646432772126) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436416017) (lf 698134917183275016) (lf 5436416017) (lf 5436416017)) (node (lf 8121032761) (lf 936845490657034278) (lf 8121032761) (lf 8121032761)) (lf 1135001675037114412))) (node (node (node (lf 40134926016521) (lf 1144050653250650179) (lf 40134926016521) (lf 40134926016521)) (node (lf 1405189058262892584) (lf 138546787237928) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 8523620447) (lf 1130533261996294212) (lf 8523620447) (lf 8523620447)) (lf 3424553)) (node (node (lf 12282159239) (lf 1144014369366392848) (lf 12282159239) (lf 12282159239)) (node (lf 1548465) (lf 9371756733043346669614) (lf 1548465) (lf 1548465)) (node (lf 128108541542600) (lf 792714907673067532) (lf 128108541542600) (lf 128108541542600)) (lf 3252619)) (node (node (lf 57728185999397) (lf 819754091852234780) (lf 57728185999397) (lf 57728185999397)) (node (lf 42336231399437) (lf 918844280381472840) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104664576181) (lf 6125057705276382412822) (lf 139104664576181) (lf 139104664576181)) (lf 10939072542)) (node (node (lf 16308936883) (lf 1135002771930857502) (lf 16308936883) (lf 16308936883)) (node (lf 12544308438262509879316) (lf 1130531059214909452) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 114852565098911132447113276) (lf 129753513033766) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 1135002771931029550)))) (node (node (node (node (lf 1204363) (lf 107214598307894) (lf 1204363) (lf 1204363)) (node (lf 134702322573477) (lf 1144026463994478622) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568553951382) (lf 738675561106538518) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1040505) (lf 15839133804) (lf 1040505) (lf 1040505))) (node (node (lf 112161729912970) (lf 112155286552592) (lf 112161729912970) (lf 112161729912970)) (node (lf 1548467) (lf 7527082324569524437036) (lf 1548467) (lf 1548467)) (node (lf 1990891) (lf 1130538761970434152) (lf 1990891) (lf 1990891)) (lf 3178809)) (node (node (lf 85837127663780156267462668) (lf 117654187327504) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 117111747289221) (lf 9150539919346505515054) (lf 117111747289221) (lf 117111747289221)) (node (lf 1067481769849749676) (lf 8707691942095406694412) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 95668450738192)) (node (node (lf 11068532865973856010252) (lf 117653516173340) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707854109071898132620) (lf 1144026463994642508) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 113039213249465437307715638) (lf 792724804888477732) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (lf 139646432993310))) (node (node (node (lf 10000375941) (lf 1144026463994478659) (lf 10000375941) (lf 10000375941)) (node (lf 65424767508519) (lf 1144052852273938462) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810587) (lf 828753601303609382) (lf 1810587) (lf 1810587)) (node (lf 3383707) (lf 127557308317776) (lf 3383707) (lf 3383707))) (node (node (lf 44531361898509) (lf 954857684640038928) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094074925) (lf 918828888426643500) (lf 4094074925) (lf 4094074925)) (node (lf 15906676901) (lf 8707601867903835865096) (lf 15906676901) (lf 15906676901)) (lf 3440973)) (node (node (lf 99517413499013) (lf 5234737180) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 918833286473154612) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976937) (lf 6789149494732342476814) (lf 7449976937) (lf 7449976937)) (lf 138546787147792)) (node (node (lf 61026049810447) (lf 1135043453861691420) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750412361) (lf 1117009263874277460) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372063017957968363734) (lf 8781541981979301953572) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 810742501865848876))) (node (node (node (lf 11208302727) (lf 117660831187030) (lf 11208302727) (lf 11208302727)) (node (lf 135801968320663) (lf 1144014369366392872) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 891813891691561016) (lf 6241820749) (lf 6241820749)) (lf 3359007)) (node (node (lf 12147925139) (lf 918833285130780688) (lf 12147925139) (lf 12147925139)) (node (lf 4228243487) (lf 9371909854331165917228) (lf 4228243487) (lf 4228243487)) (node (lf 16040911047) (lf 7674728314962298044424) (lf 16040911047) (lf 16040911047)) (lf 3408225)) (node (node (lf 819750800901554310) (lf 94564442800156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035209) (lf 918834385984782390) (lf 128107132035209) (lf 128107132035209)) (node (lf 16309182643) (lf 114358739402766) (lf 16309182643) (lf 16309182643)) (lf 116561319460892)) (node (node (lf 7010555477762724118670) (lf 94564442800158) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712332) (lf 828747552714588168) (lf 1712332) (lf 1712332)) (node (lf 1121531563521933496) (lf 1107982276497424422) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1144008871808360492))) (node (node (node (lf 13490004101) (lf 1144052856904466556) (lf 13490004101) (lf 13490004101)) (node (lf 1515703) (lf 1144030862041055272) (lf 1515703) (lf 1515703)) (node (lf 6375989279) (lf 1130533262130511942) (lf 6375989279) (lf 6375989279)) (lf 3391789)) (node (node (lf 1237141) (lf 963882476215304208) (lf 1237141) (lf 1237141)) (node (lf 581699) (lf 9297978763947629002798) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 792723703766220812) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3219847)) (node (node (lf 1400875) (lf 1116991671687872540) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1135017065582428232) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905641205973) (lf 8560027923010472411158) (lf 136905641205973) (lf 136905641205973)) (lf 98966985670686)) (node (node (lf 1482805) (lf 954862082686615582) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 698140415144149006) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1139548161054703804) (lf 8707908129171172032550) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 1144021519413788718))))) (node (node (node (node (node (lf 548871) (lf 98962489376803) (lf 548871) (lf 548871)) (node (lf 31339638464533) (lf 1144013269854748702) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 1130511268139532302) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800687) (lf 1062950678941237304) (lf 8523800687) (lf 8523800687))) (node (node (lf 1155085) (lf 98959536390160) (lf 1155085) (lf 1155085)) (node (lf 16711622837) (lf 138546787385384) (lf 16711622837) (lf 16711622837)) (node (lf 942181) (lf 16846225512) (lf 942181) (lf 942181)) (lf 3408175)) (node (node (lf 1515657) (lf 116553870327824) (lf 1515657) (lf 1515657)) (node (lf 1663171) (lf 918829987938271278) (lf 1663171) (lf 1663171)) (node (lf 7315497005) (lf 9076536751577721241612) (lf 7315497005) (lf 7315497005)) (lf 3539325)) (node (node (lf 11611234443) (lf 1116992771199516700) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 112156629123148) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104664330421) (lf 828759098526203926) (lf 139104664330421) (lf 139104664330421)) (lf 116561319460894))) (node (node (node (lf 7158066364012550996100) (lf 109964249645128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322458773) (lf 139646433083422) (lf 134702322458773) (lf 134702322458773)) (node (lf 761931) (lf 96768030105636) (lf 761931) (lf 761931)) (node (lf 991329) (lf 127555697705016) (lf 991329) (lf 991329))) (node (node (lf 43432789811215) (lf 136347495153680) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564843) (lf 9371756731943835041836) (lf 1564843) (lf 1564843)) (node (lf 8929278100447367282850) (lf 76974940848136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473723)) (node (node (lf 86441664369572064459407374) (lf 138546787385360) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630279) (lf 9371909855430677545006) (lf 1630279) (lf 1630279)) (node (lf 8523735119) (lf 6789068429939049660430) (lf 8523735119) (lf 8523735119)) (lf 112163272884240)) (node (node (lf 103915728511141) (lf 116554675683356) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 1135023662652096590) (lf 44535523106831) (lf 44535523106831)) (node (lf 140204444672215) (lf 828759099465728036) (lf 140204444672215) (lf 140204444672215)) (lf 107214061027368))) (node (node (node (lf 1105927) (lf 13087014990) (lf 1105927) (lf 1105927)) (node (lf 93694038668630720082395158) (lf 1135001672419213352) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728715) (lf 1130531060959739942) (lf 1728715) (lf 1728715)) (lf 3408145)) (node (node (lf 1225023080250851336) (lf 1144008871808172048) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8389107741) (lf 94564443078700) (lf 8389107741) (lf 8389107741)) (node (lf 7047274535) (lf 8707610875103090622472) (lf 7047274535) (lf 7047274535)) (lf 3424597)) (node (node (lf 1026915284114751620) (lf 138546786844700) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 954862083492184116) (lf 57729259986953) (lf 57729259986953)) (node (lf 909393) (lf 8781397854696597929998) (lf 909393) (lf 909393)) (lf 4496539676)) (node (node (lf 11142328850567594852366) (lf 109955994943518) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436465169) (lf 1135024762163822678) (lf 5436465169) (lf 5436465169)) (node (lf 9372058511608756486326) (lf 130852890460196) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 94568939520044))) (node (node (node (lf 11208417415) (lf 136352529055840) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651826838) (lf 112156629106728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804045) (lf 1130531062167699512) (lf 14832804045) (lf 14832804045)) (lf 3522847)) (node (node (lf 954862087049461892) (lf 1135006070465789968) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2089151) (lf 9372062976718496792620) (lf 2089151) (lf 2089151)) (node (lf 1908841) (lf 8560226073697495678984) (lf 1908841) (lf 1908841)) (lf 3211625)) (node (node (lf 31338833174565) (lf 819750793317302300) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044949476249731208) (lf 9150548930943806783542) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727329169461) (lf 6789140490831622602772) (lf 68727329169461) (lf 68727329169461)) (lf 136347495456796)) (node (node (lf 11879694508) (lf 819750793317302302) (lf 11879694508) (lf 11879694508)) (node (lf 14295916691) (lf 698136016963354636) (lf 14295916691) (lf 14295916691)) (node (lf 1040507) (lf 8781478932684030279718) (lf 1040507) (lf 1040507)) (lf 95668451147822)))) (node (node (node (node (lf 1204357) (lf 1116991671687995444) (lf 1204357) (lf 1204357)) (node (lf 93089501971846011145191444) (lf 1135007169977434142) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038389123694614) (lf 10403037198) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1148555360443678942) (lf 891820490170613828) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 42333143965709) (lf 117653515763728) (lf 42333143965709) (lf 42333143965709)) (node (lf 499755) (lf 1144052852273938472) (lf 499755) (lf 499755)) (node (lf 1990885) (lf 16846274670) (lf 1990885) (lf 1990885)) (lf 3391797)) (node (node (lf 221195) (lf 138546787237904) (lf 221195) (lf 221195)) (node (lf 97926090784102505085681668) (lf 954858784151945262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307900154029) (lf 828759097855115276) (lf 130307900154029) (lf 130307900154029)) (lf 10938974224)) (node (node (lf 1417261) (lf 1135017065582231580) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 9150539935839179931724) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150688575524852891828) (lf 11812388886) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 13087014942))) (node (node (node (lf 1409392645) (lf 112155421147203) (lf 1409392645) (lf 1409392645)) (node (lf 9002839869819446395028) (lf 1135024762163740702) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007711) (lf 891802896575283236) (lf 1007711) (lf 1007711)) (node (lf 3293443) (lf 8781695115361749106744) (lf 3293443) (lf 3293443))) (node (node (lf 95667109314694) (lf 116553870016528) (lf 95667109314694) (lf 95667109314694)) (node (lf 1466523) (lf 9297978762848117375020) (lf 1466523) (lf 1466523)) (node (lf 6778560549) (lf 7674485120582419595272) (lf 6778560549) (lf 6778560549)) (lf 3195205)) (node (node (lf 1351843) (lf 1144052852273938448) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 9298276001523035996206) (lf 127008023060679) (lf 127008023060679)) (node (lf 140203773485231) (lf 82472901722126) (lf 140203773485231) (lf 140203773485231)) (lf 116561319460880)) (node (node (lf 130304007577741) (lf 117654187327516) (lf 130304007577741) (lf 130304007577741)) (node (lf 100948774286038799349235726) (lf 1144031961552699470) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905775308983) (lf 101166076067876) (lf 136905775308983) (lf 136905775308983)) (lf 10939531304))) (node (node (node (lf 4764803079) (lf 138546787237955) (lf 4764803079) (lf 4764803079)) (node (lf 101717107957927) (lf 95663954444328) (lf 101717107957927) (lf 101717107957927)) (node (lf 1663131) (lf 138001998282822) (lf 1663131) (lf 1663131)) (lf 3277079)) (node (node (lf 12013707411) (lf 95662746484752) (lf 12013707411) (lf 12013707411)) (node (lf 12685058221) (lf 954857685445673004) (lf 12685058221) (lf 12685058221)) (node (lf 7986798631) (lf 1044931879700856840) (lf 7986798631) (lf 7986798631)) (lf 3539287)) (node (node (lf 56628540153895) (lf 6442778652) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912455614661) (lf 1135006070466150452) (lf 114912455614661) (lf 114912455614661)) (node (lf 860241) (lf 1044931880103510030) (lf 860241) (lf 860241)) (lf 95668450738204)) (node (node (lf 131403519221931) (lf 6442778654) (lf 131403519221931) (lf 131403519221931)) (node (lf 5436448785) (lf 1144050653250650208) (lf 5436448785) (lf 5436448785)) (node (lf 66528440295481) (lf 9003074047650059616292) (lf 66528440295481) (lf 66528440295481)) (lf 1116987273641484332))) (node (node (node (lf 22541129293831) (lf 139651063988320) (lf 22541129293831) (lf 22541129293831)) (node (lf 66524279136297) (lf 117653516173352) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 13154607172) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 10256632915856606773254) (lf 100062001020944) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564857) (lf 810743596881182766) (lf 1564857) (lf 1564857)) (node (lf 136904835899593) (lf 6051171644292049518604) (lf 136904835899593) (lf 136904835899593)) (lf 3457393)) (node (node (lf 57728185999399) (lf 1116988373152940060) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772262603) (lf 9298276005921082507318) (lf 15772262603) (lf 15772262603)) (node (lf 136905641320661) (lf 828759098391986196) (lf 136905641320661) (lf 136905641320661)) (lf 138551552344092)) (node (node (lf 7717969971) (lf 963865983540641822) (lf 7717969971) (lf 7717969971)) (node (lf 46734814781461) (lf 1130504670935449612) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056427) (lf 114360350015526) (lf 2056427) (lf 2056427)) (lf 1116988373153112110)))) (node (node (node (node (lf 1204359) (lf 1144013269854871604) (lf 1204359) (lf 1204359)) (node (lf 101716973740197) (lf 963882476215304222) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 1107970730014720014) (lf 135804116066455) (lf 135804116066455)) (node (lf 9408965512754617893054) (lf 13960085584) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 112711552835717) (lf 139646432673808) (lf 112711552835717) (lf 112711552835717)) (node (lf 417835) (lf 9297942734051098345516) (lf 417835) (lf 417835)) (node (lf 1990887) (lf 1130533264412213352) (lf 1990887) (lf 1990887)) (lf 3359031)) (node (node (lf 10478164980977407000588) (lf 1117009263874179088) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840344261) (lf 1135002771931119662) (lf 125907840344261) (lf 125907840344261)) (node (lf 139104127393965) (lf 7674674273965792755724) (lf 139104127393965) (lf 139104127393965)) (lf 13086474256)) (node (node (lf 11068532865973856059428) (lf 1117004865827602460) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8707854109071898132676) (lf 9371909871923351961676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69827109511223) (lf 8707754997987748134934) (lf 69827109511223) (lf 69827109511223)) (lf 138546787147806))) (node (node (node (lf 9463472261) (lf 1117004865827602499) (lf 9463472261) (lf 9463472261)) (node (lf 31339772796951) (lf 139646433230878) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810643) (lf 1044925283906158628) (lf 1810643) (lf 1810643)) (node (lf 3482023) (lf 8560226106682844512324) (lf 3482023) (lf 3482023))) (node (node (lf 11678113926) (lf 138546786926608) (lf 11678113926) (lf 11678113926)) (node (lf 2056347) (lf 9371846803936382615596) (lf 2056347) (lf 2056347)) (node (lf 15638241445) (lf 6789140484234552836104) (lf 15638241445) (lf 15638241445)) (lf 3293511)) (node (node (lf 1351717) (lf 98959536406556) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 819754094670823476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407344877742) (lf 90169483231246) (lf 131407344877742) (lf 131407344877742)) (lf 136350381572112)) (node (node (lf 8707709976289488486540) (lf 136347495694364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412365) (lf 1135043453861691470) (lf 53331750412365) (lf 53331750412365)) (node (lf 140204310323383) (lf 9076626836764408348708) (lf 140204310323383) (lf 140204310323383)) (lf 138551552344104))) (node (node (node (lf 4764917767) (lf 1117009263874179139) (lf 4764917767) (lf 4764917767)) (node (lf 135801968418983) (lf 1135006070465789992) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321741) (lf 138004279984232) (lf 6510321741) (lf 6510321741)) (lf 3473693)) (node (node (lf 1220629) (lf 1116988373152940048) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 963864884700430380) (lf 4228309039) (lf 4228309039)) (node (lf 15638257863) (lf 8560117987306438590472) (lf 15638257863) (lf 15638257863)) (lf 3539291)) (node (node (lf 88859811120685952352403462) (lf 810742494416699420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035269) (lf 900819987475267638) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443662515) (lf 8781478919489890746382) (lf 16443662515) (lf 16443662515)) (lf 5235040284)) (node (node (lf 105015240155279) (lf 810742494416699422) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510223377) (lf 698136016694919176) (lf 6510223377) (lf 6510223377)) (node (lf 136905775554793) (lf 11812519974) (lf 136905775554793) (lf 136905775554793)) (lf 1135001672419401772))) (node (node (node (lf 9740205138888510980100) (lf 1144050657881211000) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416639157) (lf 139646433083432) (lf 12416639157) (lf 12416639157)) (node (lf 6510338079) (lf 1130534361507938372) (lf 6510338079) (lf 6510338079)) (lf 3244331)) (node (node (lf 14429642887) (lf 109956397858832) (lf 14429642887) (lf 14429642887)) (node (lf 1515697) (lf 819750794927980590) (lf 1515697) (lf 1515697)) (node (lf 16040960235) (lf 6789068428839538032652) (lf 16040960235) (lf 16040960235)) (lf 3309943)) (node (node (lf 57727112224777) (lf 918833285130780700) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710733) (lf 109957605867592) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104933028069) (lf 6789140491931134230550) (lf 139104933028069) (lf 139104933028069)) (lf 94568939094046)) (node (node (lf 12282388627) (lf 1144009971319816222) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 1130533258238197772) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664527069) (lf 130853024677926) (lf 139104664527069) (lf 139104664527069)) (lf 1135014320159031342)))) (node (node (node (node (lf 1335435) (lf 1116992774085738550) (lf 1335435) (lf 1335435)) (node (lf 134702322573461) (lf 117653516173342) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108003719927611542) (lf 747682760361295894) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523817057) (lf 1071984266475061352) (lf 8523817057) (lf 8523817057))) (node (node (lf 112161729912964) (lf 5234737168) (lf 112161729912964) (lf 112161729912964)) (node (lf 1548459) (lf 810742496161595436) (lf 1548459) (lf 1548459)) (node (lf 1925315) (lf 1130534364192292972) (lf 1925315) (lf 1925315)) (lf 3211577)) (node (node (lf 10551816850382935736334) (lf 1117010363385823248) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412670172896167502018) (lf 9371900848231422787630) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1135037413930401964) (lf 9076626823570268815372) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 107214061027344)) (node (node (lf 97318390292645) (lf 6443089948) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 9298276018015710412876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140204444672243) (lf 6789149506826970382372) (lf 140204444672243) (lf 140204444672243)) (lf 139651063988254))) (node (node (node (lf 11074117765) (lf 1144026468625399884) (lf 11074117765) (lf 11074117765)) (node (lf 65424767508503) (lf 918828887084204072) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827027) (lf 1130504672680280102) (lf 1827027) (lf 1827027)) (node (lf 3178761) (lf 129756331606096) (lf 3178761) (lf 3178761))) (node (node (lf 44531361898505) (lf 963864884028997648) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094074909) (lf 9150503889449974857772) (lf 4094074909) (lf 4094074909)) (node (lf 16443547845) (lf 792724803009429512) (lf 16443547845) (lf 16443547845)) (lf 3457357)) (node (node (lf 125906229502117) (lf 116553869934620) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 9150503893848021368884) (lf 57729259987013) (lf 57729259987013)) (node (lf 909421) (lf 7674593210272011567118) (lf 909421) (lf 909421)) (lf 138551552344080)) (node (node (lf 61026049777679) (lf 1144050653250650140) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465225) (lf 1135023662652194900) (lf 5436465225) (lf 5436465225)) (node (lf 9372063017957968363702) (lf 9002902910864219226148) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 819749701120606252))) (node (node (node (lf 13355786375) (lf 1117010363385823299) (lf 13355786375) (lf 13355786375)) (node (lf 7010591510958326464662) (lf 109956397858856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369941) (lf 936849885817864248) (lf 8389369941) (lf 8389369941)) (lf 3408159)) (node (node (lf 14295408787) (lf 98961281417232) (lf 14295408787) (lf 14295408787)) (node (lf 8523341871) (lf 1116987273641721900) (lf 8523341871) (lf 8523341871)) (node (lf 16040911015) (lf 107761266884616) (lf 16040911015) (lf 16040911015)) (lf 3473761)) (node (node (lf 1035927981531652258) (lf 1116987273641295900) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1044949476249747652) (lf 100062001217590) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9224480056519836713138) (lf 8560226076996030562318) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 117653516083228)) (node (node (lf 8781505959783715651750) (lf 1116987273641295902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712328) (lf 936833943771676680) (lf 1712328) (lf 1712328)) (node (lf 136905708437688) (lf 7674674288259443916838) (lf 136905708437688) (lf 136905708437688)) (lf 1144021519279570988))) (node (node (node (lf 109960357789828) (lf 2013495312) (lf 109960357789828) (lf 109960357789828)) (node (lf 16711622839) (lf 117654187327528) (lf 16711622839) (lf 16711622839)) (node (lf 8523603999) (lf 1107994370387132486) (lf 8523603999) (lf 8523603999)) (lf 3440941)) (node (node (lf 1237129) (lf 112156629106704) (lf 1237129) (lf 1237129)) (node (lf 614467) (lf 9371765740242601426990) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 6789140486433576091660) (lf 1941613) (lf 1941613)) (lf 3375485)) (node (node (lf 3154485291) (lf 1135006070465789980) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 1144024264971386952) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905641205941) (lf 9076536757075279380502) (lf 136905641205941) (lf 136905641205941)) (lf 107214463729694)) (node (node (lf 31339638579237) (lf 963869282075574302) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364884) (lf 738675560569667598) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1139548161054572732) (lf 882806693846089784) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 819754099167117364))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 98966986031156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325255864357) (lf 918834384642424862) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672326) (lf 936826793187565582) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 115457101795695841518534718) (lf 1071957878195994680) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15944059559947) (lf 100059182235664) (lf 15944059559947) (lf 15944059559947)) (node (lf 2039993) (lf 139646433230888) (lf 2039993) (lf 2039993)) (node (lf 106994141370981130044981282) (lf 15838961772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457327)) (node (node (lf 101165137297544) (lf 117653516173328) (lf 101165137297544) (lf 101165137297544)) (node (lf 1728707) (lf 9150503890549486485550) (lf 1728707) (lf 1728707)) (node (lf 68726792429613) (lf 792724803277864972) (lf 68726792429613) (lf 68726792429613)) (lf 3359103)) (node (node (lf 15772000427) (lf 1135007169977434140) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323589) (lf 1117004865827618892) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298276040563618513108) (lf 882802294054748182) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 117653516083230))) (node (node (node (lf 1089541) (lf 1117002671837872200) (lf 1089541) (lf 1089541)) (node (lf 6936804533563976614036) (lf 116554675683358) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1007709) (lf 138000521789476) (lf 1007709) (lf 1007709)) (node (lf 3195139) (lf 129754720993336) (lf 3195139) (lf 3195139))) (node (node (lf 43433863553039) (lf 138546786844688) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564827) (lf 7822239236948668891180) (lf 1564827) (lf 1564827)) (node (lf 7047258181) (lf 6051171642093026263048) (lf 7047258181) (lf 7047258181)) (lf 3506491)) (node (node (lf 303139) (lf 139646433230864) (lf 303139) (lf 303139)) (node (lf 47834058006599) (lf 1116988373153349678) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523735087) (lf 6124994650483552600078) (lf 8523735087) (lf 8523735087)) (lf 10939383824)) (node (node (lf 97318390243469) (lf 1117009263874179100) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028331806735) (lf 117654187327566) (lf 61028331806735) (lf 61028331806735)) (node (lf 140204444672183) (lf 11812503588) (lf 140204444672183) (lf 140204444672183)) (lf 112161125400616))) (node (node (node (lf 1006706695) (lf 136347495546947) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407855654) (lf 1144008871808172072) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056403) (lf 1130533259983028262) (lf 2056403) (lf 2056403)) (lf 3457297)) (node (node (lf 1225023080250834952) (lf 810743593928343568) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1548469) (lf 1116987273641574444) (lf 1548469) (lf 1548469)) (node (lf 7449927751) (lf 828759097586679816) (lf 7449927751) (lf 7449927751)) (lf 3539285)) (node (node (lf 1026919682161262724) (lf 139646432690204) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874309) (lf 9298113875234985246772) (lf 57729796874309) (lf 57729796874309)) (node (lf 893033) (lf 828759097989333006) (lf 893033) (lf 893033)) (lf 13086474268)) (node (node (lf 11142328850567594819598) (lf 112155286634526) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436448841) (lf 1144031961552781398) (lf 5436448841) (lf 5436448841)) (node (lf 2039929) (lf 134151425392676) (lf 2039929) (lf 2039929)) (lf 94564442988588))) (node (node (node (lf 13356032135) (lf 138549404860512) (lf 13356032135) (lf 13356032135)) (node (lf 1515577) (lf 1117004865827602472) (lf 1515577) (lf 1515577)) (node (lf 16980353237) (lf 1130533261190987832) (lf 16980353237) (lf 16980353237)) (lf 3260709)) (node (node (lf 1237015) (lf 1144013269854748688) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 9372080991117006307372) (lf 12819292335) (lf 12819292335)) (node (lf 8121032745) (lf 129751499767816) (lf 8121032745) (lf 8121032745)) (lf 3342697)) (node (node (lf 22542605918217) (lf 954858784151683100) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 1116992771199860790) (lf 1663051) (lf 1663051)) (node (lf 112434676557187077582258228) (lf 7305649324896429572116) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 136352529055772)) (node (node (lf 1466419) (lf 918829986595848222) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 738675560435449868) (lf 16309215443) (lf 16309215443)) (node (lf 2072827) (lf 9002839861568947552294) (lf 2072827) (lf 2072827)) (lf 95663954616366)))) (node (node (node (node (lf 1335429) (lf 1135006073083625524) (lf 1335429) (lf 1335429)) (node (lf 93091568025198314593337380) (lf 1135017065582231582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164807) (lf 1044920335231418382) (lf 135804116164807) (lf 135804116164807)) (node (lf 1148555360443678910) (lf 1107993272284790852) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 42334217707533) (lf 6442680336) (lf 42334217707533) (lf 42334217707533)) (node (lf 1007677) (lf 6641611587432091074604) (lf 1007677) (lf 1007677)) (node (lf 1876163) (lf 16375832692) (lf 1876163) (lf 1876163)) (lf 3424565)) (node (node (lf 1269907) (lf 139646433083408) (lf 1269907) (lf 1269907)) (node (lf 97926681079912863791333380) (lf 963865983540903982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104127590605) (lf 936845488912203788) (lf 139104127590605) (lf 139104127590605)) (lf 4496523280)) (node (node (lf 24741897609229) (lf 954875276826345500) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 9371900864724097204300) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298262528114529304756) (lf 1107982275423682582) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 136347495456798))) (node (node (node (lf 4630618117) (lf 112163272900684) (lf 4630618117) (lf 4630618117)) (node (lf 9002857885867424645268) (lf 1144031961552699422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 680011) (lf 1130512369127571492) (lf 680011) (lf 680011)) (node (lf 3326211) (lf 7674737355146901635140) (lf 3326211) (lf 3326211))) (node (node (lf 9597698182) (lf 117653515862032) (lf 9597698182) (lf 9597698182)) (node (lf 2056371) (lf 9371765739143089799212) (lf 2056371) (lf 2056371)) (node (lf 15906709733) (lf 8559928836122088685576) (lf 15906709733) (lf 15906709733)) (lf 3162439)) (node (node (lf 1368227) (lf 2684600348) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 9372062977818008420398) (lf 118210990497927) (lf 118210990497927)) (node (lf 140203773452463) (lf 6125057700878335901710) (lf 140203773452463) (lf 140203773452463)) (lf 10939531280)) (node (node (lf 130303739076749) (lf 1117010363385823260) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 136347495694414) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140204310421719) (lf 8560118002699601379364) (lf 140204310421719) (lf 140204310421719)) (lf 6442999848))) (node (node (node (lf 1543626759) (lf 138551552344142) (lf 1543626759) (lf 1543626759)) (node (lf 101717107859607) (lf 1116988373152940072) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956932425629850) (lf 114361021718608) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375389)) (node (node (lf 12013723795) (lf 954858784151683088) (lf 12013723795) (lf 12013723795)) (node (lf 16980091061) (lf 9150539918246993887276) (lf 16980091061) (lf 16980091061)) (node (lf 6912794663) (lf 1071953477465128968) (lf 6912794663) (lf 6912794663)) (lf 3359067)) (node (node (lf 30239724199943) (lf 136347495235612) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107132035271) (lf 1144013269855109172) (lf 128107132035271) (lf 128107132035271)) (node (lf 1657385143260479568) (lf 7674674275065304383502) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 98966985670684)) (node (node (lf 105015240155303) (lf 136347495235614) (lf 105015240155303) (lf 105015240155303)) (node (lf 6510223433) (lf 1144052852273938528) (lf 6510223433) (lf 6510223433)) (node (lf 8121131065) (lf 828759099599945766) (lf 8121131065) (lf 8121131065)) (lf 1116999921515298860))) (node (node (node (lf 40133315338247) (lf 1135043453861691459) (lf 40133315338247) (lf 40133315338247)) (node (lf 66524279119913) (lf 6443089960) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510338135) (lf 16845930564) (lf 6510338135) (lf 6510338135)) (lf 3326247)) (node (node (lf 12282159251) (lf 1116992771199516688) (lf 12282159251) (lf 12282159251)) (node (lf 1564849) (lf 9150395804158429397038) (lf 1564849) (lf 1564849)) (node (lf 1117020816129425608) (lf 792711609138135052) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3482023)) (node (node (lf 57727112241161) (lf 1135002771930857500) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 9372062982216054931510) (lf 13758980235) (lf 13758980235)) (node (lf 136905641320629) (lf 101165002326036) (lf 136905641320629) (lf 136905641320629)) (lf 139646432993308)) (node (node (lf 12282405043) (lf 95663954444318) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 936833944040112140) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 8560226090190170095654) (lf 2072701) (lf 2072701)) (lf 1116999921649516590)))) (node (node (node (node (lf 1335431) (lf 100060793167926) (lf 1335431) (lf 1335431)) (node (lf 134702591025331) (lf 112156629106718) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553951430) (lf 828747553519894548) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1040509) (lf 1044949474571255888) (lf 1040509) (lf 1040509))) (node (node (lf 94567463469188) (lf 98959536406544) (lf 94567463469188) (lf 94567463469188)) (node (lf 94905178124558540946620442) (lf 9371729710346070769708) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1892547) (lf 1130534363923857512) (lf 1892547) (lf 1892547)) (lf 3424567)) (node (node (lf 10478164998020038606868) (lf 1135023662652096528) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 112713432342661) (lf 1144009971320078382) (lf 112713432342661) (lf 112713432342661)) (node (lf 1135037413930598604) (lf 101164465455116) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 10939072528)) (node (node (lf 11068532857727317475340) (lf 1135019264605519900) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8117504253868195217548) (lf 1117004865827766348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528440148023) (lf 8781541974282720559126) (lf 66528440148023) (lf 66528440148023)) (lf 138551552344094))) (node (node (node (lf 11074084997) (lf 1135019267223158860) (lf 11074084997) (lf 11074084997)) (node (lf 65425170178103) (lf 1135043453861691422) (lf 65425170178103) (lf 65425170178103)) (node (lf 1810635) (lf 1071946881670430756) (lf 1810635) (lf 1810635)) (node (lf 3514795) (lf 114362497499206) (lf 3514795) (lf 3514795))) (node (node (lf 95667109314694) (lf 810742494416699408) (lf 95667109314694) (lf 95667109314694)) (node (lf 9224227824150015983770) (lf 7822338316140471222316) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443613413) (lf 90169080578056) (lf 16443613413) (lf 16443613413)) (lf 3342663)) (node (node (lf 29140078370853) (lf 100059182252060) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575395639430) (lf 9297978767246163886132) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139654017663150) (lf 8560027918612425900046) (lf 139654017663150) (lf 139654017663150)) (lf 136352529055760)) (node (node (lf 8707709974640019669132) (lf 138546787385372) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465229) (lf 1144050653250650190) (lf 5436465229) (lf 5436465229)) (node (lf 140204310192311) (lf 107763145932836) (lf 140204310192311) (lf 140204310192311)) (lf 139648916504616))) (node (node (node (lf 4765048839) (lf 1135023667417153620) (lf 4765048839) (lf 4765048839)) (node (lf 105015642742935) (lf 100062001020968) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389402717) (lf 138004548419692) (lf 8389402717) (lf 8389402717)) (lf 3490077)) (node (node (lf 29139004465171) (lf 1135002771930857488) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228309023) (lf 9150548925446248644652) (lf 4228309023) (lf 4228309023)) (node (lf 15638257831) (lf 8707691939896383438856) (lf 15638257831) (lf 15638257831)) (lf 3318163)) (node (node (lf 100617059360903) (lf 819749693805658140) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455598217) (lf 9298059833138968330294) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577880275) (lf 9002839848374808018958) (lf 16577880275) (lf 16577880275)) (lf 13086867484)) (node (node (lf 131403519221903) (lf 918828887084204062) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027423944) (lf 738675560167014408) (lf 14027423944) (lf 14027423944)) (node (lf 136905775456441) (lf 1044931881714122790) (lf 136905775456441) (lf 136905775456441)) (lf 1135014320024813612))) (node (node (node (lf 9740205152082650513412) (lf 1144052854756982908) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12416639157) (lf 116554675683368) (lf 12416639157) (lf 12416639157)) (node (lf 6376054863) (lf 13288824902) (lf 6376054863) (lf 6376054863)) (lf 3309867)) (node (node (lf 14429905047) (lf 1135017065582231568) (lf 14429905047) (lf 14429905047)) (node (lf 104466222612656) (lf 7822239238048180518958) (lf 104466222612656) (lf 104466222612656)) (node (lf 15906726059) (lf 7674512144379207122956) (lf 15906726059) (lf 15906726059)) (lf 3449251)) (node (node (lf 57728185999369) (lf 98961281417244) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162629) (lf 9298122893429356281928) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104933028053) (lf 7231862349700968775702) (lf 139104933028053) (lf 139104933028053)) (lf 95668450738206)) (node (node (lf 16308953267) (lf 918833285130780702) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 1130534357749841932) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664527037) (lf 134151559610406) (lf 139104664527037) (lf 139104664527037)) (lf 1144009973803499566)))) (node (node (node (node (lf 1597579) (lf 1116992771199623222) (lf 1597579) (lf 1597579)) (node (lf 101716973625493) (lf 6443089950) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553853078) (lf 96767426347030) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1040481) (lf 107764488110136) (lf 1040481) (lf 1040481))) (node (node (lf 1171471) (lf 116553869934608) (lf 1171471) (lf 1171471)) (node (lf 1548443) (lf 810742497369554988) (lf 1548443) (lf 1548443)) (node (lf 1925283) (lf 1130537662727225452) (lf 1925283) (lf 1925283)) (lf 3359035)) (node (node (lf 10551960965571011592206) (lf 1135024762163740688) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412634141899923931268) (lf 963865984212058158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9298226494919463764140) (lf 114358605185036) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 98966985670672)) (node (node (lf 97318390292621) (lf 136347495546908) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 9372062994310682837068) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905775538391) (lf 91270471270436) (lf 136905775538391) (lf 136905775538391)) (lf 94568939094056))) (node (node (node (lf 13221601413) (lf 116553870327875) (lf 13221601413) (lf 13221601413)) (node (lf 30239992635415) (lf 94563234840616) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827019) (lf 936839992360697894) (lf 1827019) (lf 1827019)) (node (lf 3211529) (lf 130855843250256) (lf 3211529) (lf 3211529))) (node (node (lf 44531361882121) (lf 94564442800144) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389107765) (lf 9371864818334892130348) (lf 8389107765) (lf 8389107765)) (node (lf 16443547813) (lf 6789149491433807593480) (lf 16443547813) (lf 16443547813)) (lf 3359055)) (node (node (lf 125905692565637) (lf 117653515780124) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 963869282075787316) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976913) (lf 91268994875406) (lf 7449976913) (lf 7449976913)) (lf 139646432993296)) (node (node (lf 11142112669538808283150) (lf 1144052852273938460) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535523123217) (lf 1144030862041153620) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372063017957968232630) (lf 114360215797796) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 954857689941966892))) (node (node (node (lf 10134610055) (lf 1135024762163740739) (lf 10134610055) (lf 10134610055)) (node (lf 9076653869361651925158) (lf 1135017065582231592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 12349300792) (lf 6241820701) (lf 6241820701)) (lf 3440927)) (node (node (lf 12147925125) (lf 963869282075574288) (lf 12147925125) (lf 12147925125)) (node (lf 8523341855) (lf 1135001672419639340) (lf 8523341855) (lf 8523341855)) (node (lf 16577781959) (lf 7674737322161552801800) (lf 16577781959) (lf 16577781959)) (lf 3514795)) (node (node (lf 1035923583015338118) (lf 1135001672419213340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 1116992771199713334) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007157) (lf 8781587005880947834894) (lf 2007157) (lf 2007157)) (lf 10939531292)) (node (node (lf 8781505959783715651726) (lf 1135001672419213342) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 10402988040) (lf 5839167571) (lf 5839167571)) (node (lf 136905708339384) (lf 101166210285606) (lf 136905708339384) (lf 136905708339384)) (lf 810743601377476654))) (node (node (node (lf 80396297311661228071944203) (lf 2684583952) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16711622839) (lf 1135024762163740712) (lf 16711622839) (lf 16711622839)) (node (lf 17114587351) (lf 16846028880) (lf 17114587351) (lf 17114587351)) (lf 3457325)) (node (node (lf 1515671) (lf 1117004865827602448) (lf 1515671) (lf 1515671)) (node (lf 680003) (lf 9298059828740921819182) (lf 680003) (lf 680003)) (node (lf 8389501035) (lf 7305649320498383061004) (lf 8389501035) (lf 8389501035)) (lf 3391869)) (node (node (lf 3154468875) (lf 1144013269854748700) (lf 3154468875) (lf 3154468875)) (node (lf 100344237589254090412032012) (lf 9298276015816687157320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905641074869) (lf 792724803948953622) (lf 136905641074869) (lf 136905641074869)) (lf 100066497314846)) (node (node (lf 31339638579221) (lf 98962489376798) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098995421161226388) (lf 747682759824424974) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1139548160517701820) (lf 936849889374634040) (lf 1139548160517701820) (lf 1139548160517701820)) (lf 98961281540148))))))
set_option maxRecDepth 524288 in
private def p22527 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16322dfc5bf092a170a334c2e30cd11a5e37b86969b07044404c4d8187c615726acc081015d34b60988185004934ae11d81528df7005c25246f1899e0ca617d83288ccf199c37486f08df307bc15b463d825e137425245398a7218f231fc6fb0c7d1b8e29c86e28d5f1abc37c863c800b00540024c4f8306076a362c6f70d89155e25285eb0aae113a52dc4d109e10c3e17c830e827310ec2268396824f049c09c469b8a6a060c15b466b83420ada138c2710cd61be434d4a598b0a17f204ec36908aa0dfa04dc09b00160272523c3cb018528f62f4847f0b6e18424e0c10b05b602ac09147a18b0215c425246698306078c0ef46138bd20b9430946298816189e735865e8bff185c3108bcc8b93185c51a44c38c4226d2209c4690bfd0d362f385fd0bfe154c25b84a4849f18fc0afc0070c52189a0adc5e90b3a184421e855c80df0bac30a404d89660c72024c12f049e0582000c001009201bc0268045009636046c480471a56074405a8d9302b6365c26e853509ea151c6ca415b80020124037804d008a012c6c08d89008e34ac0e8815b016a364c097815f09c217246cc415b80020124037804d008a012c6c08d89008e34ac0e880b50a4604bc036815f02b613846cc860506622a2c19bc27f0bbd0cc6174860e80df012c03780010092360a11bc4e303ab04bc0af406f89c604bc022815f00de07440008049008e34b2037c00100923632000c001009601346f5800100de130a05ac12f09ae057a037c04500de074405a406f800201347094005803602ba000c669017e012c6f686690096011c69f87a101fe19a4181823700da012c02280b3000a07540eb800100de0cdc26f8ddf1be217346fc406f8826105407b861514b6187452b4001808a02bc00e801b00161e8405981d703aa001407f8669060608dc036806f0096270419b833101f2122426f834d04be07bc0a38df51be237a40008d9e9383011400280ff082a03dc2ef8a58929307bc12f47a18cd2012c6ea4669808a19a4271830301ee0cda373ce43132a023c4ae46158bd218521c7c4b9071e0c8a334c045138118c62608043063d10be097815a846f08c411b842f0166130e02680471ab110be02281630096011c0598d3e800b0d3c001c4d50665000626184a70006000400284e9011e1b9c09c86310cd1020e0888082839f073c0e482b686e70c0c198433386060cca11bc42f010a01b405f8237129202341b946398c422b7231ac21b097e15542c74373808e0134024837305c608c402580450c720b240c181b1025a0bdc07f86348d97118c22c8ade8d8311d423d8ac48c7318e41658a410c46291231cc045009a012c0248231008e0dcc31c865b85c60bda31cc0ff0f3e18d66c48e751afd0386070865a86e7042417181e305e618e4520811d147a1e843cf84750cc218d4360861f0c4618945238a45148617a423485fd0bfe143c1b9856b0a120ec425285230b46183a217c237017e1b2c21743ad875a28fe73686609383138c4a5c12f02c110be03680bf046e10ba4a4c237017e01b4045842f0d97011c02680490d96042c23e811d0cc218d4360861f133a14941d846cb8c3e2502217c047009a0124171842e8d9311fc319c5e90c2510be497894d12a6042c23a811d0bd2197c33089490c6618d436586c1075a0ec421785230c1e184c2c9847f081a252a144c4f50a6108de05f806d0092012c0268045051208da35fc4e102c108de16b82d5138628fc16b8085125e023416b863905b21afc4e985e90d920b240c18e5d036204b44e384b906020b4c2868387189e38446c58dd3056e138c07f84a51bfe156411b8e188d930b5c4e046bf9c1a361c18180ff1c1a37446c38dfd09c608dc19b84151c1d0d9e35f80e18e121b6206ec0dd01c20092144c367008e013403680bf05121b2416b89cd08e211641d6863b8d7e18ec36c84829cc711941fd4a3f81161b22372c303066d1b2616b892e8c73078c4e0437383c628fa144c28906cf0b5c03689c882c704bc271816286130b2417b4289851201b416b89cc8513188c2158047017e013421284830db218ec35f83b10d920dcc0428288800b130c00242898a460a24036804d008e39f431c836705ae0b640368049009a39a450d830905b201b473182d705b21b9273ec049009a0b5c16c8e69128d39ee38486be9cf3179c2ff4e778df61ab273ac4e302c139ce36c8e718e121b22737c6490db539b631a86c08cf71c0433d4e6b8c661b2a734c42f08560b5c16985e90c1e184c2c9847f081a272a733c2c91cb9399634786f70ca5398e1ce84691519183e2f4860e8dcb28ec28a89e0800b001400084a7061e13a435686fb0dc9192e08880ae8c73022c72480c30842109432586390759398627a85189cbf122424585308e07392c38146ed8c6a1bb2361c13102660ada31cc6390d8539760c181b49cb7179c16885150c01194631a86470185192638086508c6f18dc324468d8e021a3272cc305060e113a10ac2151ca9395e28181989cab060c16682b69ca7042423181168a731be433545378a6e124c29c40b38166004c05a46878dde1a1a341c7090d0539461f083fc8dff1c0437f4e4f8e12196a331c6df0cc51c1e38487069c9b0a6c12f4e4b8c6e195a724c10901160464723c0c31c8b194438086449c87390c55e808d1181390e045809111fd) (q (ReplayFast.packedGroup 6 0xc402d83110a460322188cdbf0a8a3712128c2e105ed08be33f867482ab07bc113415389c20752094c18b094903266d386bd1b89013e2688250806334d46cf804f02a60ce46df831100620cd2028c2f519f900c602b86b70b9a1acc11784cf05f60144094810501fa04046d68d791ad208e401880c902aa1b7c3174335809e0d646db4311809e054c1a98db882a736fc2a68dc081db136c37240a989560c42029c03909660c7a027cd35066a0dcc0a98101009e041401a83bb1b72014c17d8dbf070a35a46d68d9f019204a411c8057099e1acc35b822f0b9a03b40aa81bd015237143178e13006212cc6db438581fa35e20a9c15300b637c40274341880a37220a9c10506e60cd407e8d351b7e36b46bc8153074a36e20a9cd9f0dae08e40a98db8866b36fc2658d35009e19bc01a80fd1b7e0dcc1a084b306420c7c232838507760f4c19a43f7961e03ac57a43bb80b601f219acdbf020a36b40808335045a0fdc1dd83a511c2359c1048dbc87ef23746b482091b8d0cd61fb83350ddd0e9e26985d51c190cd637983410966120470983410daa134c29c85d50aa6182c27d85c105560972195c6cf1b49013e69a8dbf074e132c02784ef0ded013e6df83a70996013c37b426580b61af2027cdbf074e132c07e805d04ca0cd4082832b009e36dc6e08dc91b3e13346d6432b9af635d46bb8d7d1ae6129c028832a899b129c19544cb899a01742658db7068e37021d3c3a71a691c063328430874f0dcc1d38dbf0def36e41d28d01017623d236bcdad1b8205b46cf437380ba0dca1d3c3a71a6913be02e84ca874f384402d805d0dae12cc07e8e131b7e340405d8101020a0e9c36a84d30baa13ba36acdad04c636e41d28d9f0daa23aa379c72707761cba1d3cdad045a0e9c1d28d011ad2371c05d86f2874f33fc6b38dbb1b7a02ec1d386f384122372377cc311866113a36bcdbf0dae01741a0436f86de020a370cc2d185e113a36bcdbf06e60d0236ac239047635f2326c4af09e5054e378864d02a51b4e72682f68da317842a985de868336e41a08dc08d9f36a40b68d9a8d7b074c26e81d4899b36e419d8db6866b138c19a44cb89aa0cd220fc4b70995054626c841e8097012c0a844c585823922195c4c5099909c6025827080ab015419546ab8586395a1c4c301071114e618085388d53179c52c409d876a027208bc109022d0476085811c8247042c09145f38bc617ca08cc1090231046e084811a82270424089411582120452186c2f90619049608581248243042c090411f8216047a0aac12902a9181e2f286068ccb1aac33246598d561962317c6a90c5d18b636b862c8d731bbc35e46478dde191a347c6f70d1d19ce37b86728d431c0435046418e021902353c7010d711a8e38486a280ff1c2403f46958e121a52315c6f30c55121e370848688631b5421846a58da610c2351c6cf08611a863688430852f1a9c14b46778d460a5a33ac6a5052d19063508296830319dc0c0462b8cea060203fc64100fd001e31580068c5b18b4003462f8c5e001a194c49b0a31015e2678057074a0ca2263c053098d054e02b815284cb0c0c1324d818bd63602378c0570de1104e2f38412938311ec4e0438f86020e3a026c30100990126032804881a7043c069455d8bd61572306c5e90c1918462f4861082bb04bc0ae4147825a051a0a1c12d02850516096814486470c0419144fb8bda13ea2fec5e70bf917ee2f385fa8bf3179c2fc433586060cd20fcc13303f1050609681408c03179c300431f86020c7a18ec301063906ae03281aa8d6b018435a4a3d85d228f20b1c06702c518c618086309cb711a472d438987120c7a37ac2ab054a097a371c21d056d1b7e05480ec8cdf12e437a46578cae0a5c36f86a68b9b1aa433744e989b213d425244cd82da173426686e309d1058609781609cd3006c07246bf80ca04bc12d86be86230be41884e3b859e0ada208c4d91bd105862708160881f10442074e1988ca0ff2709c4d109e5384601c807c84e305ac11d827109991a7e384869f052d383e0e682b69c1b154c2dd4deb895e37aa263c4c707520ca26fec49b0a6937460978dd0880716b413143ff87fe10d4201432186020c826fcc48b0a6937d6222843f082d37c601a807c89df0d6427746f5860200fc37a44cd8252133235ac1d10169193632686b48deb0e4418f440f881e113a335c03b013117de26b84f08b371674252425984aa096415b44cb8a2e146c2fb866a8657132c17d832b080a1ad42cd86d70de934ae26984f08c7f18fc03a44cd899a34aa6f5c4f50a35094625784f082c309440b04de989ea14d2374c4d10a691ab6324865c8cdb062c15b463f8c7e1ab20a9c129099e054a0d5c4d70091067e0d5819f056d193636b866c883f16f429684a4883b107421e841e8a73154c25e84a48657132c202832a84cb137c02e833484c7098c151826482a304a40b581510a7201da117c6e90c9908b6117829b045937460338e7489df12cc2774d99887210cc17486109b2f169c1984591825a00f40a0458b814a029c4e145218b2212342c5451d8a42122c28e467f8dde19fa040c081012d3656173825c9b27128c0124d899b1238ea6c6c3c5014e14a46af4b85878a0f541e68b848a7738fc71d853b1c79362e04789929b1339042e88e209b0f020405645c38aa6) (ReplayFast.packedGroup 6 0x192c6404047807e12bc0de84d31a5613c45eb85d51c860104023405588860a9c64584f51d3500fe01f8c8b09ae1af40e9801900ca17640ae403f8c9a0ce405b8c1f007e390c01e80a90012307409c834f17e2303403a8c76807f12bc26b84f10c9a02dc60f80551a5600fc0338dd10b5a1b9201fc339037a1134221843b089200fc37040559862110c26b844900aa019c6e886e501ee106a02acc1f02e2193419c80b7037a00fc02a81ab1759015663b84af09ae307c05b864d067205c40de803f175a1b541d4863f182a2fec60986050aa2015231fc33900ea2fc401fc1ad0d6a026c01f838d06bd0ea6326833909ae02dc60f84af046237444a5815d0012074c72183a90c7e2f6c60a8c7d00ea1ad45fc4bdb895e307c26b823102ba074c4a580091c860ea431f844308923744032841909e2193419c80b7089a0a7c153843b1a5617542fe86330b8a126c28c81ad0dc32eb40b88bfd0dc201d45f34bad9806316c03a8bea8c7f30dc65081711a5631a21d4c0b7088608c426b815d03a60a9c2c986151916135c118894b00ca37443028443089210646108c77080a2eb41d48c0c855b039c08340a98086390a023c1bd053e0ab45eb822b03521c22013cc87037a009c5ef8c8302de3102013cc8717c612ec0d48bdb1d1a390c0218041004e00f40de80b717be30340238c8318da2fc46478e97017218fc0544be397c6307e0de8bde97c72f8c6414c19835a0e3404d4be382ea30c25edc1bd17be320c0bb8c5e97b330645f18bd902da2f6a607cc0f02ee300a60ec1a909763a3c28e4bd7983a2f5c5ec816517b51ad608886b4983713740e98de89833306460d4c1d983a05c40b58c22983b30ec0b38c289837318c0b78c3a983305dc0b58c428c9b135c32646b5835a025a1fbc4bb035e05120dec0fd02020fdc75681050886112462f81bd06b60d4c20c8c1b18ee0444087805b025e00940828c5118320a7c1568eab04ca1ad460e82271916303410283a91001307675586b50061306e620816518a23aac61841bd820a3ab462f83bb00fa016402e8c411836110c2248419020a0ab4153825d02ca314425782b1054e3aac7098c2d17fa07840de8c36983730740b28c1f1d56306a756c1051d5e3ab462f4eaf895e135c03d84f29d5b00dc6188165188130d66318c3502ca310a751cea302e605b46114ea3985205a461d43f7990631447558c3102e63a8a0dec1bd07520fdc4f44eab806e390a25cc10f022212e2754c10f0222127424f80249d4f136429a4e4383523842640c1e103c930fe0eb80b283a3113421d81110136025c01f8394816f074405b4c0988fa048a05bc11100c202da5f7cc8102de30fa5f2c443054e18ca11bc067046d2f76721889097a72f945e980b901762f725e9cbd3017a2fba5f2cbd517ca02fc604463d85020bda2ecc4f509ba0a9c15684af0bb2013c31e85a104c13a962d284169a57175c69549ed93da029c50e44b9891e1244012431f897200e41ab831e9d47041462f46e989ea1ba2750c56b0ab9176609784af055a112427a804f094a17642eb855c9d3f15ac2fe4e9d8c4a2352054c0a918313a3e14f82ad09ae13c43848e8f129615e4020827904553a6e3088e9989a214c274bc34b18d93a5627a863c9d2713d43194d93821e04442508d92863f0e1c18f4e918aee17f2747c10f02220514096848f00491b3e2d28610848305f42f281990d9e19e438386830c0e09040e046a988ce0b3c3544e8d8442050a745c09102313a261da84550122046447a8e849d0f04c409781da8d4311cc2f2810908b21a82742c45507013a0e2b98583094938e622c8e348337111421f841a832f066c14681969c6b0b04045811899cb38d4672833f1c713a0614a82129cff169473ec47f0c2139d617586329caf04d40c94e5189c20572069c3e901a539361658e789c9301842174e3b8d1e083a716c47f0c25384625d81449c1b15e41144dfd9b8a07126f8c4bb028537262d386109b8b198c3444dc1829606fa08dc6811c96046a6dec17d03310e061b483809b7715e42fe4db782ae3652243c62d090d35f62738d7b8462052c1368de11ad238b26bcc43f073535de07382629aeb038c1fe412585ae11e40758597024a09246b9c6970cbd35a626e815c9acf059c6eb46c78cb21b1a69ac1b10976051a680c3e1083133fe0a582468e4f0da41d741a383460adc0fc848d0e4d1a660e386870d3130ce51f83ae985f07a40a586750d0e070257ac2a5036510ae215838094b339941094a4789ae057247ac6b90ca91c9e24d85168e1312d40a146f7811e028c0918a470de7191c33046ef8b1a161c0f78e3a8dbf03340fc46858d0a071236bc6870ce91b562ec84f081530fbc05446a59cda1a92367c69f0cf2066235bc4951bf91ace25f81428d5f130402181448cdf00f40a2432189820c82317c55503f1089602084bf044a051a305c4c100860c8a2e6c1f9091a051a29cc49b09161632190c04306410e262598355007e0e22277c21f028d133e1aa84f2898f038c115436d86da13ea03ac0290172011c26386af00e9133601b84cb897e051a253c1ef05ce0982240c43308350e960718e50873f12d40a243998982051a1c2c1a702890dce01b814080070174001434180720d6403e40b183ae02c219ac399086e0e7a188c3411af103262b584a48063))) (q (ReplayFast.packedGroup 6 0x940a780cb00be300a022c087005a07ec0f880f9008a017c6a88d3f019703ac23c827304761a740af80cb0c513cc63108a829e5f2f6c796c61710d93cae3108b269dcf185c5954ed18c422d9a367c61716d519c630b8a8685173b7c5ed423f83de169c12f42358a4618ca03fc281059a28cc03f81ef05c20bdc0f18b2905b608d423e8c6d1e42149c33181490e16097c2c98606846b28cc166807f05c20bdc0f18b2901460b6c0f78a851dce2f3c51e8bc5181a1984343823f0292097c2d38234847f071c0df853d02f6009c15b4235950a07bc43482cd04be09742da80f301f603f407782271da22f6409e84f080ff28cc1668b6905ae01fc17b82e505c62f3c5948ee51e4101fe5198b6905ae2a1416681e316523b947908bcf05ca28cc5b482d716523c845e780a30d320a540f3828b037e08fc344864f0ce2198c08e86cf046a2f2c4db84e71e0601fc0bc4f21814631b42938ed90cc11a6605182d70d322f2c36786610d0e3c840e346cf814630340918bc508da1b3a794c0b31a751a6616b826d024a2f1423f86110c66164c291869919fd3c9e22182b69e4b35a4728860e9a9702945d8424b9ae6092a688cd11199602e46a54f238c920452790c5291761058e7288163085e019420e4ee59dca2da278fcc2d175d3c762938dfc9e372c9c6368a309e33166c71a8aba9e2f276c37d8a269e2b1ab46364eb98afe3ae2789ce4f1e2331b45194f0f8afe038c1164f0d8df62ef2785c4fd0bf53c262918d969e0f19e4061854b1b793c1627e81989d2708b411584bb05463a4c28d4f0381aa038c08b845f17793ad675a89ee9e03183c23f85c09dfb0f1477e4b91879a2e4277fc227056e04d40bd81929dfb30b4052865088570f3422d842a9d8f030c76386429df7148c0e34ef98b261852216cc2d162108fe72780a3047e10b40914ef7964e28c46068bc29deb13245264e599cb20d32123c593048d3bce3568c2c9de3117c777c3c509893bb606a80e3022e044c22f808b15993bae55486fb16c13ba61e280c29dcf17a42f38bce9dcb2a140a58b28956326d42cd8b968a0f290455889db158a01cc05285069dc710d4222839c9d973b2c4d64e8582663a126bcc4331af13b862f68187056d3b7e166813d0afa08a211fc10b1c9e1a0c11f869e98db11f46364edd95c22f9c4dc4edb81aa394a76cc687038d3b5e243896a9dab2504051896a9da704041164ed1859a0adc113813b1a593b3e09e857d0459194632886609d9b30344e08ba69d972f9c56a4ec593b62f9c4a04c1595222f9c4b5452b9d8a2aa2283c3bf0de513264e68c0d14f9121e4a08c0d1359053616d81228097092c124814d00950e860df8295049507b660a855083d7351c7248dce80ff04d4113402b814e0b540be82c30bc60424231808b098a2f9c32786550d061a7c323867f037e07140f581ed018206640c984c9029e14ac1d08507005601fc2434c0d81460b6c6064ec98cfe1952763ce4f1d753b165f389829d87260c2cd8b5a9d8325ac2cd8b049d7f38142f88e089d7b01940ea4ebb94162d7423d8a0b1906048a75cc22d0d5e0ffa75bc0a509893ad62948a1e9bf312246fc4eb3878a2e8a158c2ab053a0ac40944eb1878a0312618c36118620d8a757c2ab053a08a2756c491091e0aac14e8189045608a402080db00493a6e56280a513b53a5e0f9855c9d2b08a4115804102893a3e3e287c909493a362818aba9d1707cc2b7815a9d1311744d24c158afa3052742c1f10049390e4e082db1bf908fe0df823f023935d637f85f29a57393c0914ca18d4e1912610c5b51841323e15b817b033131f60ee8c7d03bd322e0c481e083a310ec22681d10735321e17585e90b6a16c4094c6c302520ada641cb5d014a282a1cfc03d073d32060598c3b07510586030816098fb01844a54c7783e60ada636c0a3024531a6075811c971726942cd8b8a98c72c9c0518a3098bf293453789c11399316e15b86c3030e129261dcc3b162202944f74c43964e2ebc4e08a30988329942cd894c9877028c0538a1e8b17162c53746e586ca0d7402e86e4986f016c217421583060b346288215036130c618a83da985b029423d8122984714bc2524c218b62129260fc3b9070130760c3836c982b17842ee84ed0aa1303623c812297fb14b41b64bfb830e13ea1c2c03d07092fe6075847902412fae07183fe97cf118c71a4be386260ffa5efc4a517b6056412f4bdb8b4216ac25246f785b61bda267c2c11d1106061da8e84821b12cc267407f821a01fa095c12b030118ae095862a8d6b0b045d6464b859e1ad21fbc2c50c95087610e83f680a70d6402944e985ca184c2748610975b118474547a5859e038c2c2822a8df7117c71a459b88c2166a314c62902411bce09186f301891b86219843d0dab15fc6ba46b58af217ea325c463023118fe1e680c28bb31184046842b8186190c3228e4f0d4e10ac09145158a2a104a2cdc08d023115462d1859a846708cc0df44ad896e3a521fbc0cd0c5d0ea66548d4d02de34e20d5cd311a72059c654413985ba0712093c4db0a6102de08880ad17a500ce01984ad024d01d608781110f461e94012406780c2356202ac0190df5011e20c85c0804f009c628403f807a0fda013cc87004e307c01f80471882059c6184047808e0154291803f0352390c00482b1054e) (q (ReplayFast.packedGroup 6 0x145409e8e1d180208c450b81af146108c608e82e5005a0b3428a82f704e604f470e8c0104620b6c05185b9147a176427380b307b62e146ae45d9936a2e5c6e08ef68b7300b4166851516b6260c1e6808d1d8d08c65938b05035f139c1e680b318760f6c6ae413d805a047413982cd05ca0bdc09e878b0f1a27bc75a81af180235f4518413d84623c940168273059a145409e8c010b72052c2ec826d09ce37822ecc0a305ae26d45cb87ab079a023407580c31786190c23f86831df618ca2dcc2cd0a2a2c9c582826d09ce0f341ed8e2284e70b342c185110bf504f601682cd0af239fc70385fd026610cc0d787e910b6028c0a580eb04e5047609e8ccf005a3874678802d059a1454667813d05de379416d80a31c3a2ac44358b6b10da2e6c4dc81ef079a02342ec80c309fa190c2fd8e4d1c9e10ec08e8c0d1dc2039c5e38e830b720982558c0a305b600b4166851518da197433086490d0e186c5588527051a04e272dc61b16cd3876703813303de206c0d74de5805a1f943f48b2b035e186c5934ccf999e1e343c5813d005a06bc678ca350c3628c2667c2d7005a0b3428a8ccf149a162c5438a6518da0f343308647018602344a64ccf846204f46f2812f02ba3924217849709ae004c004802d059a145466781af137202645958b9b179a023405184e719e1379609e8e1d165600b4166851517360f340a580a310da21ac16b81af13722f342ec826d0a7a379461f8d3a9c3b333c09e4e07859a15e432581a90451333e16b8eb1005a1f943f48ef9035f0b342bc864b0a22142c0d4822903e6178425284d30bb904f601682cd027a27bc51a8527035e094450541af939a27bc1668231029630dc6e7826d146215e472d82f7142e0a8c0d7808d128130de0ae8d69186e135c6678e0702ee38720d7c2cd1b9e341c1368a310af2192c0d78228827b04f401682cd0a2a0bdc16982e115f22dac5ad8983014631b46e0c08d17b30f34328413d805a0b3416b813d149a162c5438c6d0cba198432486870a4e071428a828d188104f6118813d029205747248c3709ae2f6209ecdc11df22cac09e8bcc9df3186c16b8b271d63052c7904dc1805a0b5c16685791cb617f42fd82f708a213f4151822b01aa04042ee85931d62027c6e089b917363bd61e685d89b830b5c23e8c090cba198433186490d0e1c2c3038edf022e3b6c1468dc116093b7e293896a9db7023408a4eb19876096a03fc2c50b3500b601682e3005a0b9403f42ed858a394a03fc02d05da01fa5eac617137101fe01682e11db60524758807f0ce205747248c3709ae172477380a317a918ae1f3859f0ade3a5a003c62b000d3b6e03f802d05c21b3c758867101661724773814b014634e276cc0fd08393ac6177802c8d7f11fc73a406580ca1afc4a584d70bbd3abe0528eb09a4f02940af4cdf8892110c20c433d867a337a657c513013100b6140802c982707bc12e402d805a078c609402d850200b2653c14b1979310e38285f2805b00b4609c2cd05ed02fe6548cef017e3522344cca90d12351a5eccc3b17a902ee6548ca3017633225eacca903d61a260bb8d4c851732f469c80b91a0d096e69c8ca902d6351a09ec14b04da373a016c2f500fe0b34016812f046e1a240f78bd904b6098427081d50032018402d828b0b4e2f5409e8c0097ab169c6098c4317a9304e2d385e903de0b3477082b71842067475784bd1886300c03983611825310e3108c62982718845bc4c03994e32ac0b98cae851707bc1668c03051613c409ec13d096208a2145cc0303de0b3414585d51dc2009c77385c90be2028c6094c0383de0b346018ee10bfe0a2e0f7828a98073b9c2e480a317ab303c5ea425b8d1201fc016806504b602d435e833103e12f660f78149059a29342c589cd05b6185c54385e9147a3bd43308687038e06fc291817b1e4e184a344c02d00fe05746b48e5109ae183c0f8c5df0bfd00b601681f100fe1a240f7825d059a03f407d8227027a06742ff85e918022f6415b468983de097c76f823f04ba0b3407e80fb0456089c2ea812d17b23b8479741f1805a01fc30b8a87047e3cc2016c1f1005a01fc76885ff0d123caa600c4f114b6134c307468982961ebc051868904da3ca2344c0a305aa1eac0758bc308fe18cc29181c70d12198c62147ab85aa047433087ab175d2ffe29481c68f5f1884518427385ae0474330865f0d0e1a5c0e383a10a463be20f8c02d1e6201fa016c07f005a07c473f827315f22c7c4f7847905ae2c440598c3b078a1bcc69f869d82d63542139c2730d391eae2948ed88d3b02cc61d8d3e84e739fc2f482cd0296282c5b180a3181a198432386ed01662d742948e43078a05ec062816f02d6059c2a78c031a6617c415b821b1aad07c63678ee70296185c51a80a30a6e02cc5d985291a89057e1fb8e450181053e2c985dc81973b9c36782d50296185c06589b9178e28d403582c5181a19743248edb020d032e30b8bc7146a303423c80a30cc21bcc3438545038d01166008bff056d00b603f85c703f61ec43d687ab0f5e29342c58a57139a253416a82c50ce217a473f8ef514fa197433080eb0c921a1c1fb8e53005a021c02280b31a4e34a40a780ca808b0b143248e5301aa0fdc043802d05aa1bfc23182cd03f6011411582270abe04ec0ce85f3056e14f4088810f038e) (ReplayFast.packedGroup 6 0x3bba0f6c2c3005a07b479a89411d8a2734231864f0caa196428186950cfe1c140cb81990be605c40b38293052a157c12341ed8586096c0dc802d05ae2e9c32e865f0c9219ec37f869717ce3b2c281894d01d6009c038807303da177434e8f1283db157c127406584b63dbc73f806b037200b44ad86cb13b62aa452086c1158a2b5416282d700e201cc7aa8f4f014a03ac28380bf0cba197c32486ff0d2e3bb408380651a82157c0f685f29a831774115869d8b26079c02541ed8f8a1f2474584fd0a8e14f434e81cb03ae2ff40f6860e8d3b1a746a08d4509da13ac2968e8e9edf00b42e486cf1edb185c7b5ccbf1eaa2eca123c2470bb9349e0168d271eae00b475c8ccf0986022c0af80a51ed318845d74f658bfe2f2c30d8bce9a4f096c171802d1a4e39fc7b28f5796d2330c7ab8a329ecb3ae46678f651306320c79d4f6585ae3d92667cf35143e3b141e28cce9ecb2e9c32e86610c92191c5f38eaf13392e9e7a78bf9174d3ae64ed8aa90d823d945624d27850200b46938adf16d226dc5198eb90c9e393c7a78bb09a4f00b42e48617137232fc6938bb29ea30a047a84f6788f63d9605283c516b53d8e0528bb29ec3126c24985c09ebf0c4c7314615896e1462270ce750c1e11fc27085c0848b11fc30a41df9ae60912033c1df00ce0772743c0af1d0d3d761138f4702893d6e23e86f28afb12ec28c456f83de15f42b78bde8cdb17b43364f5987c2119418983f89eaf2ec47aac0a5078a19447a74f539e9e2672781c4930a313ae6160802d1e1a3c0c75c4f5184b6196e163865a9e9f0b5c6164c778bd631da7a6c1df03b613744a54dbb95ba022c4da4d0f859e36ea1c9c5fd0726026a05fcd8b12b6023455d40bb817602fc05c80bd1a1d362e0458d8a84b70a0412d4f4b87d2113a6e2cf371b8a28c27a4c4bb045119be7a3866f044d37261748dc89e8f089c25f822a9e8b148c3094f419c862d72788c17d1c8537160518bcd1e2237146364f1d8c362b72789c229056e04d40bd81949e0f028c78e8c6c9df708a425d8e949bfb3d0455d442b8a4637f212dc02d1e0e0b3c7898efb1e0e096c16785fd08d2264c016895b011e17ec27e86a9134a25ac4dc82dd0856250277dc02d1df63c1c167825b0d5217ec2fe84fd08d23d1455d8f471e262b827a3c08d005a1aa456682dd13b610ae051842a9df700b4548808b1e0e0b3c12d86a90bf62c6427e86fb0caa19fc0cb813504520a8c77d4f458582022c0be8e891e873b240cc4f41983e2b1279fc02d0c713cf62d382609e33028c11a4f07858e00b47838f1385ca3bea783cf071e79020600480809e1b2f9c7864f11979a0b7429381c49cd7186c5d74bbb89be16f2119c5e50465102e16a82dd16d5096e12d8585081639ac5dd8f111282289c22f8c3b1dde287a788c2e502fa161416380a3046a3c444ce8e438a52390a788c6790c9e0b040458e89033233c627e8412846b0b6c72786830246071423682349777102c73585850af23cdc6788f11014605f4160808b17762efc22f86fb098a193c32a86830cfe071429f8198977731b432e86490df6186c5dd4f119372186c4da4e8985821bec5c54e6b881616144b58b1901161bec32a864718763ba458846ef85de3432205c5830ae616142bc85e7058e00b44ad87c90f8a276c5488add159a028c16d845f0c362b8417286c102461974330865f0c921a1c7358e89088611fc56a8ac5081614a47218aa902f61bba744c2e50c6613a42918413038a0a3478c440b8b2e0f7c075840a849f17cc2bf8e8880ef093c03b4f07805a3cdc79f8f111e8226dc5e78a331e26330c16080a31e0d3d0679f8bd502fa022c5f386550cfe1aaa79fcadf1e73185c570423398da197433086410d0e08ca799c1731bad310e32c8c4284b700b40f282c704b6329e17282f684b700b40f282c705ee0b840168f3d1e72096c70382c70546089c0718ca702ba394424a848909ae3cca79ecee716513cee045815e9a6332a46a381711a613ce679b8a851482253454389cd1e2b3c545f34f3785b60b7451a4cc395be022c4db4cbf9372022c5704cb1997e32c40b98cc29e6b276c04589409e67177c2c34ca785de04040a58ca71b3605c46e74f2f8212195a795c65d0cc2192432380c11a5e2a141fb894c9de72ca457c89ef182a2c4416b8ef29a5f052c69d81711a5d3c463218e4f1e563c445e74f2b8c8a19243218e4f1d8a31b476e425b805a12fc0a2800b001200dc01e825b058e3bea793c43307f53bee0f282f69a572da42958a0b16ba193c16d847b1a553be607c81069d8f2ca44b58a91182a396e0458e1d8caa19fc0cb4e0796d214ac5b58a0b0c9e379616e8dc19c9e31b26dbc655011605f433f819284b70b8421780ad05de0a2c12d8a4d12d62a440458d0d02d6328a12dc28b04b6052c520894d0b1633be0458cee84b7295c50580a304b536a632380c69afb165c6b3c3df0c5311e43144ccf9c8a031a2ecc5d91b52359c66645d98bb205bc0ba8d9a98bf0f6c70a4b5b85ae1bca57ac0f31b6d2ac605c8cc690b7028c0f547ab95ea0bda2ecccb302d232f2016c281059a00b42dcc2e303c60bda299c497093a14c2118c61b150506be26e8532823b396c5b5402d805a0b3428a811d0b162534532808d079a030c321813d9c9e317a08ec02d023a09cc16682e505ee)))) (q (q (ReplayFast.packedGroup 6 0x10cc03e83fb06823d7c18f8b851a9e35740b68d3c808b00b433886cf008a10bc773814b0b92028c02f8269187a34ec15b80ad003618ba02fc02d00b3185c5a740458ce200b400a862f056e111c2208ee7008a017c0318419019500d62af8085006a2a144a6858b051612e41fb4035816e01647928085005a07c422685211b0e00d2290c02d169a2da47728a3303d21a6201ac0591e4a17a4016803517ae0adc10e862f019e041a25cc6550c8e057e2a580c2806b016479285e9010a00b40358101006a01f425c82b70c5e034400d80991ebe14842a989831416028c0af45539cfe30ec795815f1dad12e622484b91b06364c7af858e889b2be44f78f5516210b162bd84a483e317a400a862f033e11242218bd71d46184431980fd00ba154c26c84190b82175461a4059810a00b42ca867103e239246c3805f00c6016400a8bd70c5e0adc0658447088210620f8c02d0d9e3b9c0a58045085e17240518d2f1a76057c1348978808b1b3c01680150c5e0114728815d09ae07c205bc02d034e132c02180370352002c0068009085e02b431780b7058a17a415b843b089a0e7205bc42f058a17a415b83db016d0b162ca82c50ce32ca45e782dd0b750b163678ee7008b052c02280a30b9108c62af802d054a0b4c17282ef0b2a166427e85bb0d9e08c40d8808517aa0a2e23182c518860fda118c03f099600dc0058009085e02b41458231029609a457645bb96523b945e78f21146516660da81b3007a132a2cac671150915a60518a32868304041a083fa8acf11f409044e1803a003c04c4485890a2f342cb8bc6890b16542cc8bc2871f15a42428566849f28c46dd824e86cb2dd478b894084b7345466880b91a9d08c66868ab11a8d072e2968c22805b0a040164065859e3bec300402d84b60b8c03282cf0bce00b411882f7039607bc2dd8e4d0bfa160c1b281cf1826097c07d8c8700223d721b2c4fd0886009c5f286110f5a1ec42968c208397096c1718065059e08c417b86a9005a072c09981e7055607cc34a84e10bfa2ef421984690c263a4c05f83db1bd6037c1c785e106ca1c146c48d4116cd138612d82e300ca1a5401685790b06300434e87a504b6019434a85790b061b2c01684e10a5e3a0c747876310362114360c08b1ea9138612d80650d520b8c016861309c211fc0f0809f10da1b045ae89831de22d82360c02d10da096c03286a90d8219743248b751b761ebc045812513592dd67aa8b75133a117c5d1486d95522b74722812515a91b2e171849d092614b478084e88d3b15e404d83a70a123a0c29784e119151a5612d806505c60b3c016864b0bf639342098583086602fc309861102a21e3440d8f551089072e12d82e300ca0b3c11882f70bce16ec2fe802d00ca179c167825b05c608c417b85bb1c9a1b2c2bc85730b061a5436182b7039e07340e586130c1e11fc2e0869d001a002406f8ef88f4b282c4e68a311e6a09b42738d188d3b137c3658f5d01f6036c034869c8d2b13f4221802717ca18443d687b102a116ee17184330876383c30943a7803e004404b423184b60b8c03282cf0bce00b46a281ef0f4a16ec1188ae1150e26e465f8bbf05821bec32a867f074e13f40138c8e874f00b45438065059e104c4dc8ae1177e1bec32a867f197e21b45cd85051a3605c40cb4231805a351434a83a71a4e00b412d8065059e0b8c0f785e705ee13f41188027039e304c07380fb044e04d478e81970cf2393c30d8a310cdf11f416f8120874f00b403282cf074e104c05f43a780ca0b3c20983a68b7707bc33780df01f6025c6ca82610222062412c43a7805a01946a2869504b6026c16781ef0d960b8c2f382f70bf639342b9843b039e304c12f80fb01ee089c2dd83a70d5e137c1b083db0e0a347a3d7c7af011639165548a4104da2b726a2c02d1a8a28d47b58b6a9a8b1a540168d270d2a047430d8d41849e28c2693c61b1b75322e0f0808181023562365c1010d950eee01a83ba98130b7c60447af929a260c13689b48d2b00b403282cf0af21a540f787af005a019416785790bfa11a405f809b1a2e019401682cf0af21a540f785fd08d202fc64584510c9613f45ba86550cfe065c0b88a57139a3d545374b759c6a2dd2645c02d13b62aa47aa8ac4977b0404755822c90db2b845df8b9b13721bec72281ec8f5f00b403282cf0af217f423480bf0d521ebc4368b75930625047aa899c90db3a2432a8647170a031a3d7c02d1d711006232839d088a1002382c3c507a62dd2365cf5d006e089a360c2d71cea11fc5d3424f9eaa2eba032c24f1466093c0328275058e00b456f81ef198626dc1608bb1014a0f1426280c308be190c3228bbd1c9e19ec0718c2d044e0a4c72b469d892e13646458024849f096c7a8806504ea0b1c17381ef005a093c31c85ff09860b0c2f4808b17ce195433f869d0886184c30881d30a5a304c07d8f5d1e8e00440078c208d3b09d416382e703de073c77f80fb1825093e12d8f5100ca09d416382e703de00b434a824f04b60b9c0f7802d1e721a7433685030c2e009c543469d85ce185c435886d0add1a5674a82290a0f12d42f0424f847e091e0e98d9683db0f3404780c680cb349c7a8825b005a0b1c14082e300ca3d5c79f87af1da2130c0458f551ed101960168f571ede17a473f806503da260c6418b5d08c6) (q (ReplayFast.packedGroup 6 0x34da108c5a71b2e097c13084dd01e60752043c2e1061100d64bc826f1369001e003894d150a00d41648a4117ce193c7278a5707122732025c57b0ada072a003c035005a0b241798087006a0bcc164802d000e25e44c1895b04d200ae09b8da50d6637c475f4007806a0b2415c8211000e2aa429581370116193c32a8e4f0cfe064c1498eba800f00d414c802b059208440dc831f0096157c003431f859212e2108c02d153e2f9c3278e4f005a2cd44ff8f4f168107c62bd85e0805700d401682c905e600ac043cb4d16d209a4118402b806a0a64164821105e600ac0438af9155214ac0f88a0b02fa3c64327408789723c946e7814b010e0c7a1c4cf4f14dd092615e845f01b2045a118cb4d15be330c0a7c1371a1a16446d2404585ae2fe201ac045150a00d44a682e305ee078c520808b17ce193c32a8e4f0cfe1aac5378293185a273201ac231008a293452b8a85006a022417785951e62273416a802d14a607a473f8a7d099203ac32f8697029e0922118c045149a2a144a68463005a294c15f8a57006a09ac541808905de165473f84c90cba192437f8c411ca60fdc06a820901b202142f98a7709fa2f8c20085dd0bc20c642d184f281130bdc1728594808b011417182f703c602247ab41c589a61712044c04505c60bdc0f18035011106ee1e28b40811306ec0dc81c50972012e0dd81e90462256c4a084c3133a0b5c73f8c2d1eaa3d9c4d6865f011201cc025423183d2001c2f88231068304dc0f542318c72276c75c8e7f05ae2e9c038807315aa197c025c5dd01d61a5c2c9804a83d7022c70e8be6838b00b40ae41bb805a2cd44c18aa90a56140c09b8e5a82bb25e454f89ff011603367aa8b408087010c1cc4045808a2da40168b4d04d203341778b6916520b5429085ba819b3b94594856903d501160168045019a2cd45548af90a56260c15f842c819b011401a81e50199033e329868f0419021e2f88086819b0bdc16982e5038a08c47048c490be2021c0a5834103d6373c0dd8c36810f2a4409b8ec6808b00d4022808705de260c0168b35057e2be450586cf019a033c2b2856116c22d9c73f85dd0bc22d8c2d18c0d0cba19247618e5301aa2f8c1ff831909e5033e57c8a0b014602cc6ab40cd85b6028c4c18463005a2cd415f826f16ce39fc5b18c0d08f2197432486ff1d86394c06a80d904122d842f98be30a962d5403986f2810f0bdc17286ce808b00d40678087071215840f4842f05de011479280cd029630ec79440cd964e27bc73f82d70bba2c7c2c980cb81d611e41248d7302410116773814b05aa17fc2e4804502f6032c728815d09ae176a065c5f1004e17fc0168c3d1bc60adc0d48d9d041635ac07d80cd019617742cf81f8885f0bdc1728ee70b92052c42d4389805a2bb40a5838905de00b4576814b13fe028c02f8f251e510e2657681eb014627fa067c035010e00b40678aed03d20afc4f782d71c120bbc77386211e4a2c9c6f38e7f163e03ac23c8d91024203f432e8cd90d1a08ce0b3820e819f052c7048de705de39440ae8f2509ae176c2ff4087805a09a41368aed13fe2d2c16a814b0146021c177805f1cfe2d2460686610d0e2ffc5a0408785ee0b9402f40358abe00d40438a41150a10bc4a64087806a157c0438aa916d210bc4c14087805a00d435980cf0abe00b4171844d03d209a40438adf198626dc09b82bb041e33f46148c2b0d221a4c04d867f1c96065c0c98f0d0226152c2a3817b01aa36fc6d782b7071218bc0688e62810f157c226826903d206e415f800712b625044ce813705ae30b4107868f0cbd001e15f826903d208cc2318109057e178c0f487c70f86276c5628eb905ae30b47aa800100e2197404386490dfe190472985f301ae13fc00344b99eda1722119c13704662f9a226c02d169a25e454f842f8116140c14540cf806a033c217431f805a052c57681e9063d10be0168a53148229345428a57129a07a40be82c317ce0b542f18f2e819f00d40f280ce885b04dc6db402b805a2d34402880912f22cd40158aec86830afc2f181e90cee0a5c61786971c9633fc3028edc863f0afc5488c15026e08ce71d8652846300b45a6897915da27fc54f8b4f1e6e3c52108c02d1de630ec6958269169a2014404897900572a7c0158b40819f00d401682f705a60b9406781f1038a373c0a58aed152225ac09b808b1b4a164437741f19c0e2be20e2c02d04d225e457689ff153e2d3c08482c1014605f411940cf9ca2057426b84950912177c2c440358b7200d205bce65042100d611882f70abe00b401a817b016e294c5268a85139a295c4a6858b0b2a0afc0f485e302160b6c11a84630cea1bf434385f30a7a071205bc17b016e3c9406785211651033e0bd80cf03e2282c0518f4083e306840ce817b0166052c16a85e303e20afc1348c391a7630bc0518eb483e3052c01689ff014608d46978d430c8606fe2a580c4819f178c0168aed12d62be44f782bf03d2042416b82970cc610b205bc02d0ce2178c3678ee71e6e052c02289ff128228d415f81090a4e30ba022c5e30216028c02f81bf057e07a436b403584620bdc2af802d016e00d40db84fd008a294c542894d057e118c2f9813d0df9011625b84fd005a009c02285e91e4a1b0c15b8555043a18bc06880cf0b1e006c011800d002a02b42748c3b020e) (ReplayFast.packedGroup 6 0x794016861702262bb454f8979169a0b2c2ff852705ba07640fe8b348227185c0f280070bca044c16585ff0772080c143823104d22aa44c18af9038e282a118c2cb05ee001c0168641082611a46f885fd1b4a157c09b82308c8302fc04d86ee8bff0b2c205c2e1081508c64ad8aa9159a07a405b4113800e179401689b715be2ca408482bd02fa149c16e8113185e08c413e8b688b930b2c1dc45bb8b3e0f9c20b455789be155a2cac17d0576190215fc2bf0be5164614a81e914160b6457c458b8b162e642828ade8b171404746458985a23a7a2bdc01d002e3a1a2b4c86900460b4415b408788ca0e74043839a8a4312ec28b40b7857a02dc12440898a161444610408786260f72003c087005a0b24044818303c6001c28a894d14a629bc53282bd08c202342cd86550d72307c27e8520827b28c45b382d71e3d022604382c9005a001c28a894d14a6299415e8461011a046409e864e800f001c54186211509001e003808705920a1c0444007800e2a14798856184fa0202003c2f5000d154e77e899c8a8b2c1416d8a168a570a1c17b45218b3217ea27fc1f704bd13260f4820e894325e40468b3a8047128401181f88973006c0068098889b1554108442f8abe084a216c2bd04922e2a213c2d10a29102e13e82f68773119c74843af86d20ee41d740b781b202da130c1f504c1021e0438a40819b00b406689fe880b00740078096829f11a40a741138116042408944018b560322043c94d010e273404582c108020a4c53780a5078a131406184510c8a393433d8f04880327340458efd14dd0e2613e8d16868313f4726431f805a2a7c4ad82bd017e2aec2cd83cd1c8d07fe16585fc829f143c2ba85f8819311a420985fd0a12143c0644113829e044a0e3c0a3011605f40e3864503fe151406142d985b63c1a120c4d5094908be14d826083ff05f4342808b0c92071c2138e348227022c16081091c6a044c213820503fe08bc0c9414f8576053a119cdbd1d922eb2108c4670b19082627e85050826264a101c40b15f20b6459541fd82fa022c16081090332090434084211c9638d20ecc4fd0a0a104c59d41c785820424324867b0c82044c1018192837f0b842d386d2829f193c32a869f0cfe053a0afc1490381053e14a81fd0325021e52089cd01022a144a684631c6a193c727827b0712295a040c02b000e2a1404089cd129a29045f386550cfe193c727808b0d560a4c6168a6e810300b452982bf129a0b8404381e3149a185c5438a3d099219743248c411ca6092406a8a771e62169c6cb86110bbe13442ee843d0af63d7c279405f896a051a015c05f005a00ac5a689b714660af404081e315be330c09b8bb1014a0f1406186430c8a393c33d8c2d0526064a062c1c90de902060168b4d00be001c17082f705360b24661823104de2f2c0408bcf0b4e07640628bb0810300b45a68adf026e352c604865d0cc219ec323815f032d00ae02f800705c200ac0f182f3010206fc1048137038e1d7c3b1814f09850826016880b100e053c03f41bf8f8a1f2431c814f8bd2169c6cb8611039a110c15b81f70396177425885de810308245ea402b80be001c170802d05ee0a6c16481bf0056053c1088d4703b218e404580811a19084674d8211011602f46868dff01360e342818e04829f3ce402c808b029d06fe003802d037e250401a86171372169c0ec899d018b098405280fd018906fe003802d041208cc18f806b02e203140ec81c7037d07662d38d9703b2097a062c0c51a610c7e0168f3b037e169c6cb825f04c2076407e8ca884673a6c1088171038d084674d8be70caa191c045802d199e031c0528b410a960d02104c02d1e7201640f5c137038f140c0f5402b92f20bdc164802b12b506fe54f826f15b904e65a7826f17990316384868880ff18845a5405f800e00b402f8b4d165226dc51980a3018a2f3c51e8bc5181a1984323868700fe1004137816b17963c240e140c585b6028c0168b4d057a149c23e8c6d0c363c8432e86610cc62f2c34686470d0e1c2c09c8607052a164c2ee855f00fe05ac119407f9d5e2ec202fc00705c2017c15f807f0c2e26e4261896b147a121c33086870c8e250476a82110b4e365c0f38523038602cc4ce831f018901fe00382e100be10bc202807f0971031632e86610d1a1a1c0e1814904c603f42ee8cab0abe08ca03fca3d08c60afc170826f00fe28c477b8c6317860b6c216407f947a169c6cb86110a4610f461d81bf0a460afc50f83c5018a01fc7298249142e03542268a26818b193c32a86830c8e03140b581c3838e0a4c0e141bf88c60afc16d8ecd0cba198432486ff0c8e1a1c72981c7041205ac0df85f2880b101425cc0b308f330ec6a84405947a2c7c4f7805f057e09bc59385a71b2e1844291843d016630ec58884051d82394c12480d5163211362ee85df1ebe15ec7094405878a11e43278e4f1cf6047c1d884051ac110be2178ee70c2e172405180b30a6e2ecc2948d54885f001c02f8ee70bfe0e6479b8463057e185c2e48bc701463034216c4790cba198432486ff0d0e394c10485f30a7a152c0e3816b0de50e662d680f7080608dc20e405f805a2bb44ff80a300be18845a58399080302cc6a84399805a28f45a48c0d0cc21a1c32382db0146365c29181c716820c7e0b58eae861300f40a342b982e2))) (q (ReplayFast.packedGroup 6 0x300405f8979136a00d409b810389ce36ba05fc02b0866393416585fd096e00ec2f482e508861b0c01680bf101627fc5a08c21078a029428484c508c22cea05fc2c1011600ec17280070b4e00ac2198e4d059617f425b8c0109fa17a422186c3005a057409b81970d02392c2cd80bf01d3139c1378dae817f169c4328b970a12308205ec55903f101fe16b80ca8057001c016802b050e02f403f8b4c817b001c015827b1eae001c01582870c720a1c00381eb098501c6084810b1281016623383f880a315fc263403b807628d40168b4f13720af40dd8051084e2e6c1e6859b011a19543238f630185014601d802d150e06ec165815d137228d403880590272014202cc03b137200b40dd82cb169e2a1c5708137197e0ee43318bbf09fa387437d4051805a2d3c5438ae1026e0b2c0ae8cbf137201645e684e7017a026c0288cfa817b04dc16582bd08d2104c2fe84fd0abe065c33c867d0d02393c339868f1c9605e410781190292079c14881e908422dac090827b01ce365202cc02d169e2a1c5708137059626e414381fd00b101c60168b4f150e2b8409b8a351656079479b8c25038d01665a78a8715c204dc0ae83b91b4a2efc08180d91ac500ee016803b017e016430d8b4d1696109c01689ff16760b24250807115da0286171809f83c614aa038c2df18da028c5ec406d81461bca01dc0bf0592186c0dd851500da00ec4da8b97057a166c1e6808d0c9e195472787070c8e030c04f8a3118c60b7c23e812103060b8c33481db01ce0bdc291827b0c0e04746e88593083a121201dc2c90a2a001c01683b90bfe0a1c17b82d305c603a405082bd085a0e4c104864f0caa194c34186ed0d1e02f46b686ef007639a4335406d817e0b240dd85150c36078c03689b5172e2c9c15e859b05ba193c7278f1a80db02fc0f182c90376145400383b9050e028403682030b2203a415e842d0412193c32a86530d061bb43478071017b09a40b8816b02ee02f457c40718a2a0ee4104839300e103a6003896b13063ac44a04071800e0af421682310ca6157c34785fb041a06b40b385e1148e3422036c2c90a2a078c1dc80a1050e001c17081ed00da05c40b5817700e20ee4050806b057a10b4104864f0caa194c72786830dda1a3c05e89ef05be11f415681208143096421683930c9e19547278647018e0f342a28b0518da285a036c399077214542f38007031a00b406a810103b20b640b5806d072601c64b5894105ba3c82036c00707720b640bb816b02e201b403885e50802042415e842d0c9e19543298e4b1c9e1a0c376868f0d8a02f43f187e7160a2c644f78b1f08c20f7c16f847d0242302407486a3014218b41b5812b052e08041f940bd8a4e0b740e081c3052a02f410981130a9d0b6612c8393194907b614381e307320b2417083b90a2a179c00385e503da0b641c4820913263b7c4b589a5128226b42438401079a116c16e83df021611f479086610cca10c40b786ed06ea153a200c99312d63b545ec848687130ee428a8007071233d405c83931a4a3b7c61f8d708713305c03585e7034e067c6b281671ad6094c08342d9800e0b840f1802d01aa07641c4839312d6250424382dd1e420b6432e8167051a0a54346820c872710b4046864f0a8a2c146e08a1683b300ec6c181d883db07b46b78259041310b406c820884b3264c4b589411daa0f3416e8f5a846310b405b82098c9e2c646f28a2683eb0b7463641ed8202334a0ecc19f007607d407241bb800e10047b2415d8d6637c42fd40bf817e186c6dd861b14620b7c77e8e6a8227157c78540bf822602fc0dd802d02ba2cd2066c08b019906ee0168617169a0b2c0038a9f03b225e404583b9168a1bec32a867f032e191c0f681710376031a0f6c27d005a185c5a68a9f059607644bc82c101160ee45a286fb0caa19fc0cc829302f6065c37686470c9e393c00380270bce201c405820901ce19d404d8b3b03da0f340ba81670a9e342430282591a390826016856713fd02fe1188561000e0b2c1dc820912b62aa456681e904d2117c12480b70caa157c35c85fb0bfa13f423480bf1bf908261658007005a04dc15d8637130607a413482091b1611a42fe855f041e1a2c7278f531281082613481e90596082415d81370cc6065c6f8867d0d1e083c143855f072633f231bc2bb000e04dc16583b9005a022c33184fd032e19f4340868f1c960464775845103d209a42fe855f041d15860038401850e00aa118c1130ac20b2c1dc823112b62b344ed82490c9e393c74d8c0884630b2c2ff827d05ce001c09b82310ce21d8c3af894105be11f431b8d8b0802032406281590bbe134427581e11316027c03983d30de518de23e82df000e0b2c10480270ebe1d8c2ff85e7005a198c0cb8df10cf21a0433d8e4f0c6e1bac09080e70cea026c4c981ed079a05ac0bb854f19f218140e482591a0919d6165827d080203240ac82628ce3001c09b82cb077200b4045866309fa065c3408e4b0df63c5c16f8efd1745198e16584130bf6026c3598d030a9619061ed8dbe84630b2c2ff827d005a07f43b1875f128208c46c58413080203246f88db50c0a36cc2a9c4d10bbd08c616f855283fb0ee4016808b03fa13f46f8819719fa1a0460c8e4b1b7e1bec75941fd882617ec04d86b319f9044e089861b164e2b740be8dc48227) (q (ReplayFast.packedGroup 6 0x6f61668c5a8377115c22c84531351068e17485b109fd017602e803700f905e6070812082c3023c045893882af055c0bc816102d205d4658417982ae05dc0b68cb082c332d40b78d9c82af055c0b0816502e232c20b0cde102ce33520abcdaf1b4205ac65c415182a2373c6eb8177197905460a88ccd02da331a0a8c16f02d6380a092c46f080d04766a88cd30172345a074c2490d5a0112066c56d0589030604885051c3a1ad205fc0910a0a08ca05bc43b0682009a040c4670f4217f2033c563016d01860f48594809f03cc0ab8262808f0adc12681da807b09540e7403b895e12dc2ed4035895e3982018ce210b9e3902011c4f9036d006e2658147097617ea003c031000e00b4015803b0bd20b9416482f7003617bc143827b01fe0414089804f030615ec01a80230c22183c21984430a5e14b42fe8e4d056e15a408e40358af6060c2f785e9036606c427e85110a16019c013852f056e15a425285590aaa184421985fc803700c401d82e500560b2417b8007005a17a401a827b01fe041400d8061009e060c011861108860adc01e8f4d002a00242e6403d807a397425d81470017002c00480ae807b00f46ac8147002a12340fc402383060b2417285e9004619a40ed8f4d0c1213646e88015001202f40a382b7091a11240234023830605840ee8081030604b46288e5d056e12ec2ac802302a1020601e8d59028e00540318c31017a0f7438282b717de3322027cf251901006e018803b05ca00ac16482f7020a09ec01a8007005a17a400d86110c1e110c23f8081030614bc0d981b1009e17644a5801503460e341c886e50e0a385200dc03100760b9401582c905ee041413d8035000e00b42f48081030615ec0d981b109fa019c01382b70ab2008c05e815100360034657408180763c9461d80b30355018625a8c00806b00c401d82e500560b24295403185ea00c4015803b006a06940d4802d05ca020472685fb0866119c25f85c30c2100d6003802b00760b940f18081084e00d4308860f0866393461d8c3f07b62e140928c1b019900d601d82e50056001c040842703c600d47928061187602fa030c02b03c602ca01ac03b006200ac164808103c600b42d880b3037a00d424584f51c9a08442fd4035807600ac0f182e5000e0b240408031084e044c2da8061016606f430485e902f210ec36180350bf613f4044878d0ec61fa441982db01463bd201ac03b05ca001c01582c9010217a42da803103c6109c0898061016606f4304817908ce114401680e9006a17d40dd8007005a063403580fd04ba0aac0db80850182190c3228649023210b414689ff046a2bb20bcce4d02f213f401386c281d303a463184e71c4906f601d842705920b942f486330866110c72686c318760f6c5c280891abe1fa4294884482f3396472681bd17ad0186003802d03aa004c004805b00c202640bc818d0377318c13789ff01462bb20c6cc0302ee0ae20bcc13d18c6139c68c80b919a904f66998d5302ea300a074cd3b1a6605a46a9403185ea00ac164803b05ca001c01685e9010203a409c8031035206740a38e4d0bf6003421d856b03f20ada05fc3db170a033409240318056001c04081e3084e00c405f8c3b01660f6c5c28dbf02e232b205fc0b3024900c601d802b05ca001c04080e903c63c942138e7f016611e461d83db170a02fc01841398a2215d42fd412598760f6c5c28d4e81d3109c01d81e30b4e365c6cc8e4d187602cc1ed8b85183606a46a780cd9b7e02fe0b28d3c805700ec172802b059600b4003815d017e03a417b826701fe041414381130bb2374409c8da7019a2a7c4ed8aa91d36139c0f481251a9a2b540b0841c819b001c09b80cc8273093c5b3411385ca0b2c60084b1095e17ea074c2f50076001c05f802d05ca00ac16580e912b62a7c4ed8aa9158a3a6c15e826903d23d3c7b3831f0cba11a4209850f0c921a342fe82490abe2b3410783b902ea300471240e98076079405f82e500560b2c2f480cd0226183c30881cd0866110c72685fd01d21b0c15b84b70aaa1d8c0e54113800e02fc01d81e5019a04dc016802b059605741728593027a18cc29681d7022625044c1899d04d204e2089c03b05ca164c00380bf019a04f431984d9026e00b401582cb02ba17a404580e9022611a4134809b190633b2066c02d12f2033459a413d807611fc21980bf000e03a44a089ad1306032e16b826903d2032a074c007026e00ac72682cb0bfa12dc27e80bf005a057401d82e50116065c33c86811c9e392c124817907723004074813c82f30d945b040bf80760b9401582cb017e04ae13d82f6817f0bd405f411d896e15543d0858c817f00ec00381e5005a00ac165815d05ca17a405f83310c22366429781d30a5a075c2218e4d0bfa097c36184b70aaa3a3c0e5878d0ec60e9c4058845011604dc0528cec817f00ec01582cb0b6a02fc3e487c51d360c7c23484130a120d3205fc03b0b6a079401682e500560b2c05f86330a5a075c09589791016201c4ff811d168104ae01d82e5017e18cc29685b50b4e00b401582cb000e05742f48137025625044ce803502730294699412b800e04dc016815d0116044c137886310ca28c45d7811d869a0f1405284510989044e6148cfd0d86026c2348e58817f00ec2d3802d00560b2c003815d05ca10cc72685fd096e) (ReplayFast.packedGroup 6 0x37fa017c02f00ae31fa039c02d116101762d48416805f01cc0178043015215fc1108c6105ba01741ed85e70bd20c4c05885cb0ba6324c2698c8481632de45c0861916fd02a6058802e80e700bc2608439088e02a403983fd01630c843058355070e051464240a9805e02a41908355190a00bc054832106ae2f8401780a906420d54305838706d605dc05885e10bce17a410f40b18ba23242054c02f00860a8415784c680af00bc2a58c890152314a02ac4190b7d00be02a802f18f1015602a824100ae0d0429e8c9680af151c02ac02f00aa31ec1918c4c80ab090402a8c950646315202ac5ed0bd2049c058836c805f0d942f685e9005e3a64017838900aa054c2a68c5506f632542f4805703ae14da02bc1af188a12a402e85e91822397c02b83850d622fcc73b82b483b717b415982a90bd214c429b84dd03b500be646805502a60e24017853f06f6150c64a402f874617b42f5812d096a00bc252882f06ee0de42f685e70a2e09c2017c4b5074601742f685eb0bce135c28b853f188e1bc43588c571cee0e145fa802f06f20c345b9830f09d60fac2558587193d0e2602a81530bda179c1c78c71096a0e241c78c7100aa31ac2f685e90a7e3a6463a438f80aa31ac0a98c4b071e1524639438f8bda179c25d81a90a3d0e2628b8c7286f717b42f3852086cb015463f42b5805e0d92138cbf5070a315a10fca8b0c2e2a22109ce73090505162a38c8880ab01540a28c84835f17b42f481d3035d05162a38c5301630c8c6444073808213ba02acc530646015464484b514b614f4646405580e60c8c109821f096a17b42f585e7025a13ac25280550022051402f81a704e20ad41c4838f0162185c41c40b1803e179c28087b5050a02c45fb8bed0d7a05ac5f440b186f602e463a80b118090e3e39e85010e490e262f685e9071109c62f385e9107a09c443d42b58a4a179c417884f04e31404644421f97c20d6c109c3d918a601ce2258439064601cc1ce4153889610e41cb803f0729017602e8339043e314c10981530c61087e19c83dc842731bc63c833b18fd017619c821300b9054e22584390152054c1cd4213872209041c78c7108820c0c09684390bda112c15a84c10aae326c1098c4506720c84318804304e2087c64c427183f60884138421f83f6111c2af8e19043e09c61388c6487230e3c63782dd09b61504646438f871e0d2c19c805d80ba2f821c7cc85048304b425a8240871314c464e42138bda17ac181821286eb17ac2f48bba86db150462c42418bda17ac181824086d7151c633436586f60c3a138c5cb04e10c8e2f685e706450d062f685e9024d0c8e0d4857c85bb17b42f5812d06021304252421984321b7a132c0ab1e210836172861084170b3472a8ee10a69054e0d386ae80e7069c1cf4033826e0302015c5d709da12bc0158e270a960f74710402b80e617542eb84ed096a12bc019802b02a60b6449283cf0416187c496420b8b4e23c410582691da62392039c5d50bae13b425a84af006600ac0a983d300e6082c1ee8dbf1c7a38540b2853d1bda099471f420b87ba0c8a039c03300e617542eb84b5095e12cc01582d919a6387c7148dad1da604041068d6f07de082c5a3415385b20d0416e815315662ce409b8da504d22d5c2d38b7b0c3e2e0a1a0c2d911ee164c5bd898d141e187c5c185a70b4a2d5c5bb82d701d6011432e86610cbe192434386971c722acc0f18aff0146052c1d043239b7e338c0b88e20863f0b6c05184750de5083625985d502020ffa0a9c2c7041a0bda08ac1151976335c0b28cc4822b04540b8816b1b4504566d881671bc500f623283f8805700cc25784b50bae175401581531b86389c18f8165022a00f46f94153806612bc25a85d70baa0c8c1a0817102ca04540a9803d896612bc27683bb07ba0cd2015c0330baa12bc16c84b50bae00f4280850306460d040b2815306ca00ac0b8811486cb0b74311858a868317c46e343238be238a20a9c5f11bed00ae269805b1296054c2d381e311722afc30c802a807b00cc25784b50bae175426980271912370c713831f02ca04546f98e1b00b6252c0a982f300790c7e6e181711c4d0b7616487aa806700cc31180071161045667385f119d100ce2ea84af096612d427685d7022a00ca0e3c61f151900ce16c8a6914be171c1eb83c71b7e38f47208e331c421414103830b0066199c1c7411589da175425782d914be12cc54283cf05ba29e423283ff07f2035422283e1073a29fc042846f12a2071c08a82df9cde120a16ec2d912a22a142298a5f079e29cc1ee8471066a39047198483010a0fbc79186da85b30b2c2fd42c583de09dc263420988b2114c44582090c4a172444842b985d6183a156c50906d90a5e0558c32831b02ac7214143857a045a09ec18d027905060a08143001212244a5423f84f208fa148c4611db504e6168813884cf0b5c634425f83162ff212ec1b91af5096616b82df15f90956239847513a5093e1428f0e849b11cc23a846f145d08ce25e8322846311cc23a88a8829b028c0a6421389c61292108c445086e0ff2107c2cf0c01083615182990451082622b84591125080e22c84c484030c840d3833483fb33240b58dd283db12c425a822883d7116422a8453131d07661678e830c0107560468930838f115c22c89508383115c22c8455132d))))) (q (q (q (ReplayFast.packedGroup 6 0x140c282883680fb003c00b807c83230ebc1eb82f107a6003c00e83eb0322025c1f64191825e04b40c883d887db04bc0968d071946059c67d43eb8e921ecc3d684630e2e38d43278e4f0ee611d40a6857b0f450f5e0988133078d0ebe1d783d687b332cc6d2816b1b350f5e39c86230e5d0ebe62883af0d850f4e3e986230f890ebe24f84910a32003c00e8097025e04b46898dab1bb20bc47028165075d0f3e098813305920f1e62882b6878b029477443bf801e007404b842709c10c461888db88777036467943b981ee100a1dbc133025a207470687fc875f1e7c0458748874f10dc27d4331869a0cc21d2c3b70e4d0e8e2c283a4873f023c046896081330f6c1ee83550739004e009800901310e6e1908631049d0c8e191859a872f11dc1df8327864e0ec2156c18b05590e4e2d1852f05710e160a38610870316cc2d7814486d711d40a6436581163d0c71c411786ca045a14bc297138108f622f80d906d508e611e82391bb508ee6c7823b1afd0dee003872e86f301ec03c802486ef17f4219843b0c221b0c182433785a2162409c8e790a1605120a3c4d91cf213d40a341bd8b4e0cda0bcc47502f2120a008c0110379076600881d886eb0044742408180220202066c01101990226008808881930044064436d802215ba0e5c0110395012e008804a8253004409442b180220ac21a6c01118410cee0088c86860b00442a842b5802212b2122c01117bd09060088bda843f004427440dd8022037210ac0111d05068e0088d2c832f00443d0414780220d320a2c011094900960088024806f00dc0a34055888217a4223837500a9049e1728244818704dc0cb40af950629c45218a670606253a02cc0110346072a00fc277094d006636286ba8023007c00c80af00221ca410f81270cd20e6c19d81450e3a14a46af839307b50046093801100b2078c1bc40598676004402c837b0676004402c833b060a030c30f879c81870cec1ea812705b6028c09186610c8e030c15a836d0c3e109c120401186760e7c19d8381070a049c10f80190022007c2138099015e21241ed82151b1a0dda1c8c2751291088617282208703189419d437786ee0cea1bcc1270592102c10f849705c6060c63e436d8c3e1dc402c836c856b0ad41c2412786760e440938459072d049e1c8833b06f20cec09383b307220e5c1c08625098a1e440528848872f0db419d43918676049c1d983a30b920e5c1c880590c3e1f743ce8771098a0294428439780b2187c3a0432b86560e5c0b28f3287470cec15ac05905690e7e312861f10e90c06172860e824f0c04093849d091e146c10f8e3d0a7a38fa093c12706750c3e159830e87370e6c38e80a50ef10e6e05580a70e290e5e6e781691c0509461638250872b11c4241421583060bac2f4849d091e004416481e3036a06c428b8221042a051a1c9c4270c461cf21c2c6230c4a21c2187c02f036502fe16080be860b11cc23a879c84430b2c17b421f861e0884182833b0a66016410f4305860a0ecc29983db06760164311862510e2212421387910f9e0294101876686db18943b3433d8ca2048a187c49d092e180c29843038a0a133a110c33b044220ac02c8302860b0cec299805906f10b760f182dc86031274247830506020e9c1cb833508d21462181c33b04421894413421f892e123c181830109e20d720a9c2c7070905161e083d50e5101661108019003e01641ea830f0f020f7441280af014a356a02cc153028a0a1c02c83910e22087c1e08728843f016439684830db61b7432486ed0492087c2bc8720861f054c0a2805907220f541c483d502a60514143805907221bb410f8579061e1e143a383070ef90c3e0a98059050e0f54376821f0af2191c17282cb028a0c0c180830f1d5e01ac1b0835f09ca17541ed860f0826148c27e854e861f0e443ab884110020c1e16f8248843f0b2c2f082d90bfa139427e84331e8a153a0a9c307050e0b940a9833d10c211bc3b68459043e1cf424186d90db6393c32483931c720b1c3eb879705ee30340f187f4860f0cf40a9886108de1db422c8301060e215c1908811043e0c3c73180d505be050a187c33d10720c3c32a8647067a20e4110882906060c0439e808d018e01ac1b6430f857a0c3a1c9c76d049220421c8c45908a61d6a1a2c34519b50d0613f8340871f1ae436e43898dba120a1c3c9c101c30384241422f85d209f42d3822f08150e1614182f6870318943e7437b8c3e1fea036c2db00d90de6312873686ef18943f7436d87b60d7a1b5c24906cb1b1c1f94357876e0e021a5c1210d5a09221a4c2e51cfd094613a8250868711a4687422b859e08aa1a0c1ef05d23cf219fc1e904d6165c03f433d8c460cee00387328673164c0654323875e39ec32743218afe2faa0a2c46d08e611d42378144847f0ba411f430f8b361cf2186c1e31ccd0b761718c4e8443088419c8019002201f202cc57700b10ad615a8f2d10d10ad630f862310f50166180830700b1088619c83dd044109c623485fc82a711fc0a94241811a20f2110c3030602088466e8ce10676338a110c303060208841a183491c61088618183011c660cfc71b421f87aa1cf20ebc34b067906be1f686a282a70c0c1838ea4828b0c0c18387891d4a1e72093c3c1079220ba058c4890926146a054c3e11e4e340202bce1702e6) (q (ReplayFast.packedGroup 6 0x4941d6837f08b20be417e8249042620543258d0f09fa11a441d83c906fa1a9c36d83ad06fe1164241826388ea1e6a109c61f06fd04961a4837f0c460eb417281250776172442983eb1a1e192c14185791d1610cc234812f097620c409c822d07921f0406a8091003104961bf862306fe04941e483c1109a1724416883f08d20efc68787fe824b0fbc1d6837f08b20bfc17d81250906164c36c8301041a39ec7388523087a10cc1d5840907da2134073881703ee39340ff827d056a098a092c3ad06fe116417f82fb042604921f7c37f08de11d41a4878687db210c1c08782878f0dfc23782ff05f60f1a0fbc1f71d410fae4298803077f0dfc1d6824901b2194c36283be87b316a42cf802087af119c2fe85f90536143c284821505e236040e5426b87ce3a5a033c1e904d6019a1e9c3ad05f20bfc06c83f4879f0a142ee43c781d60114313840c877f0be417f845307e1048e0e587ed108e0f0409143bb8692217a1d7c4750e020daa1d6c761075e1d741dd876f06920eb21ddc61f0ec10eae17d82fd07820eaa1d7c7450ec20ebc30f876e875f1d8423783810ea60ebc2d383ac875f0b941d7876108de183c291875507760f0c38743af8ec2115c3b58453075e1d621ddc2fb05fa18ec1d543b78e76186439f413188ce04c21d7c5c9075b18943b242798c4a21ca115c27904550dfe003873080330be417f82fd08b60dfc00c83f086370be417e808d08c20dfa091c2db0245037606e801706360fea091c0ab05f60bf423d83ad02450e562db841c87030bfc17d80eb08121b34332804486f70b1c37c4379805a2492085c08d02160532115c1ef04550d3623984751451025e17282cb08d2025a198c33116fa188c5c14337866e334c0b38dac866f05940b58cb68083010402f43318c3e185c5bd400f801e0eba04bc00f012d04c600781308267003c0994305801e0e52037c00f00dd0bc600783308567003c1bc4245801e0e020a3c00f028d0906007833680b3003c02c41d9801e0762040c00f0101033600780cc8113003c04440c9801e032210fc00f0565072e00781ca8097003c0254215801e0d320fac00f0609065e0078244828b003c120412f801e087a06ec00f01b904b60078214804b003c0cb4021801e051200bc025001f003c0fa812f025a369c6ea816702ca332c0828e00801f005c0078716802f07d401082c918a2005c17841f586f607d41dd873907aa0edc0f187d30ed2212c3c984591d6d0eee311837a876f0dec1db81f50c46187c43b43b98c46001a1dbc2f3002e110c309849f093214d20fac00f0e2e0bcc2f381f4875f0b2c064425788d21802129c25704a60ada1a3c45f01b20fca0f8c02b03e1015e02b8dbe856709e415942438786090a03ec2d700f9075e1a381d6874309fc1dc4391859216e2187c2e107210ac615282b0806f12d401b42a185420c3a1ccc50d18390db60178c2a808f0b9c02342d585aa0e82122c2e704890ace173836c840306a41004051850a01420dfc27d037d0ac615982b080df11fc03782ad07010e5623f83810c210e16312894e86b3189445942998c3e29ea11ec61f151504ce23f813185960b9404bc3850c2501d60528a6a803b093c3578320802f04c409985e905ca0ada007c5e7001e005c00e82d1012e1b0c1e7837b03c6109c05b807507aa1e9c3b98749036302340c8409785de0efc0d8401d801e007404b823c8487029c101423d8bce0b2c0d882ef06f61b0c05b87730e921e7c22c83d5098a02943d4423b88ea1bda11cc2bd0b3507d617780b70d8506c6098812d059606c4010419186d6042e051865081cb09fc1cc40ad87be08f203ec0eb1af901861e18394804301f401080e5053204cc09682830452089c07d857900c20b9409780ad0baa0cac17840e580c2008403e82e105ca0a6424c84a3026604b42de80e5050203ec11340e5825e0a04056c0ad01ca08ec6c240e5848608e46e740ad9c1608e46c74061804201f417082e5104607ec14c80610b8e0a0c1db88210c322062030c2e105ca0f1c4114021804201f417286170c4621aa010c07d00420b8c3bb87750ef605f415d82e10efe0b4c0f482e50f321794389878b0e86042432b8e38804301f417182e105ca008440987d910461fdc3db812f025a052c09b8d9a804301f41718017003a02b408582e105a600840308359078e03940fa87350c3a1cba072c1e90bca19742ca819080c3008403e82e3002e007405682e1001e025c1ac80610f7a1c8c072875086b3003c00e80970f761c7c3a780e5814633ba030c5e5021601f416981e900c219740fa87390e3217241d7872a80c301f417082d300c216542e48358804301f4171801d001e00843dc87f10fbe1c6c1e985c90fc203943a6809701160eea1e9c2e30fd618743f2406190421f4c030880e878f207430e8818875f07a408582bb0bca05f42ca869f0cba193c0fa82490e190d6603e82e305ca1f643dd87750f721efc3a582490c9e393c0fa871883231f2c30e87c480fb01f42f385e903221f4c3ec86190f89064603e85e70bd2064443b861f10cd064603e819106b217a40968617102604dc61343598bce17a4178c7b30f6e18643d6419180fa0a8431e407d826204cc03e82cb078d01f603e813102660bc41e3407d87a606441d7812f025a0fac19584fd080a01f41ac835b066a) (ReplayFast.packedGroup 6 0x17ac2dd8df50bba10cc2aa82b7033e068404c404d8692071c29b8037073202cc17a804d005e06a40ce81a704020dbc19a8d79062a0c5c02183d901ea18ac04a404d81ca058c026833701fa000c27683d90871000e1198002809b03940b183d502d100de05983490592106c1ed83d5038e0bbc17a80e502c6116c02684ed09d611246df802f033a069c305829101fa01ec21c8079006e020c2cf83d91d520dd40084291805e2f4c1af82b7052217742cf84150432041a148c5550436163a026c3d50a6e01341988e3f1ab638cc148830b0c462c2222dc0e502c60d241ea82f5038e14dc0b481a90a7510e61a98ed8817305ac05c4337866e10e40b8816b1b3d0cde19b8dde846716a401584f2807300e411941699b7e05a40b981651bdd05a671181691bb9115e10d82b688973d641cc80cc889338840b28dec838f188c0e343a78272177c36885a907b20ebc1208187074d0c360f18183059234d4186444782e236fa001c003083911160528b148883188c5b84439866e330220dc6230c3e2f02207c4bf07b1102630f8a28879f187c4e943a387b2177a148c0a701460a42197c0a5162d0a462938a2483b3029c0518a20833718ac2bc81d90b520f3a087c46707450256204819b083a106c087832f065a068c1a28095062e3b8a147c371081d07661d7864a80d301e403441af88d2076204ec459021211c42cd808d06d20a4414781af013910b60e5806e807b16a401e44218c3e2462087c10f1e95068e0d18093002d105e1e083c911f106d60c381b4881b16bc2f4840d03f23b8412243a588e20e92206c489091a122c0fc869a881310d424043458a26143401041a38346005a041c08303360dc41ec41d799ca075c1a28e2e880f13ac276802087870f0c1e58b8887e7167c1d7403d87c203341ec83190079068e0d1836e87cf0f9c2ae401f81ee007a07ac0f507e5101622984551425100e1e183cb170d1006312889087f335a4728812687eb0f8423286d487e703c400b43f18c46189449443eb8c4a22921e9c6230c4a28da17ec61f0c4628ea146c61f0c4624b2095c2e1025509f613e809f04f2109c146839104f60bf41e983f10c4a0fac5c983c7811a3d52146c27d013e09e421382fd051a0f4c31284751726042c59042fd8c4a26ba13ec2790596028404f827905fa0dfc126827d084e0a341f9810b078d0bf613c809f084e0a3416582e507b60fd429581e3050e0bf40598d4f07f2100469e8f251b2e169c60d8d991c9910060b5816d02ca32b46ae8dbf0352192c01b43f99496298c0d889ca87eb09e44cd842713220a1c49f8391024625a21f9c61f17290fc63128b6487df189456b43ed85e2306c02c43eb8c4a2ea21e9c62514550f1e30f8b248173342c05c8d3e828b05142ee43bf827207d200cc1f5057100060008018877704e412085890396168c15c43b7811e3d521d7c5110a16008217fc471014e14a41d242b583e207d213cc2ff178a027c13c82b514590eb615e811883630f2c0d8427985fe2f1416483ad05c6078c2958278875b0bfc5e2809f136211641ea8b23145a038623a80e106d50ca624683288757004c6ac42f985f22b0a18dc47506350e060f182810cb50dfe30f89b286fb192471c431b88e2287216ac14b03860b54291859306010bf617e89ec860b1ab471c41a5833a069415b43038606023c046895886072ae4045899085ff0ee404f428d87aa2e4211ac61f150101de3218645046a1924146859a8033006403b42bf88ba159415f42fd81460294587412583c6049217cca6d026e2cfa168c61f15b50ad64d88ad908b20f5426280a5175509f630f8a2e84f318945e4412388f60be204fc91b056a09f449082e504f2247c09182d105fa027c46842fd923609e448f8123120e11c421388fb11420be629480ab138228fc1d24123917a246c09182b58c4a2472091c279123e223448d8907060623ec2348d0f0246237a13ec61f123509e6311891a84270a1476741258506196a091c2cb057a172472685fd122213f4457855f01b2092409b86550ca619fc3478e81032902261438ca68033084c17282b501120be400c812506fe1e3c23a8123092a126c17d830510aa217413e838103fe207c10a8d9881130064092837f0112084c1728301060a0bc42c986250f1e21741e3881e81130be4092837f075a084c3098301086611fc7b08e4d011214243128835108e0c0c3e642138426049413c837e85f70b2c04040198916122409282f90596020415a885500320b6413ec12d077e203200cc48b05f212241658081024a0ad442a827d075a144425d850f096e1f3441a80910032035406c880d050208b217cc2f906fd09f61bf827d05f31894092837f0c4621ba13ec12506fe0b2c15a83c904fa20d215ac62506fd09f6234850f1cf1098e23380250bf10496092827d056a21e42f183ad06fe116408482ff05fa0a1c39f82f90fb62f9c131864e85f30eb41bf845902120bfc17e83910f360ebc3fc42b584fa0dfc09283ad05fe0bf430c86a1056a197432c8287076e38e43ea83910f2a0dac3f9426384c61a8a13ec125075a0dfc22c82cb0b9209f432a86530cb21ae436282b510b20be441d84691a1e17f440a855f07a50be61d6837f07920c6c39f42b5875a0dfc22c810905fe0bf42f28473086109f62e4812506fe09f430f885884fb))) (q (ReplayFast.packedGroup 6 0x15e411541d7826e21fa07dc1370c8103c607d80f083ab187c220419d8c3e06720cfc61f033d04c630f8130838f187c46241c185ce1be20dbc887011e255a0dac61f128d06ce30f89be81f7180c30e80fa836318944b641ad8c4a27c20d5c61f0c462cc20d4c6250c3e2cba0d3c6251679068e312899e834318944ee419f8c4a2b920cec3b915cd061e3128994830702fc4f041638c4a26f20a8c62516dd04fe3118ba08277188c3128ae2826318943118bd0823b0ed416f4107928a288c4ef8243114d04160e085c903d503fe04781d481fb137475e40478796011a072c39f112a024446240d387aa105a05ec2e106f502ee001827c816f16840fb40a985820d9203dc4590905015e167812d0bf9005657d834115e1004e16785830bf50016273825c80070b2400181e305c60bdc1c0812b050e004c002801480270b8c0f1818300ae3d3400480130619012605488d8806f23544e0890a8007000c01b807b017601e201bc0030092000c164834908fe0b94308863309b202642458187180200dc17b83f106b2109c05b83db082e006c0b440379bd20b2417a8281006e0c240d940bb81ca058a05cc90b120a23ac444806711b901e630f80788153243c4e088a880930124213828c80f31894495404980a6187c02440638c3e22a202ac897049221f2029c61f11b1012648788a90246240a023c3c9120500f629483a48007014c0018047002a0e04002c00500c6002c6ac830c800b0e4407f82c903c604ac1c082e30306107402a800500f100561c882e303c6060c164866905ba1374024803d070204ac7a68dd1083a005403cc0bd19be0ada023c05307220414023805780160eac1c0830c808f014c33483db03c602ec1c88c5105c6060c16481db008e004c7a640538166015c0358053084e000c05c405780a602a402b842700060b240418095025602e41e9816301460ea469c81ab096a05ac2788d4701fe01e205cc09507a60f5418f40a980ae014c2138003012a0f541ee8d4901460f4a02bc053084e000c04a83d500ae01ac18f83d280af000c0298427012a020c05983d301460dac330868705ea015c04a814900f6070c31285290151015e213809505b611d41ea80a3067a021402b86f280b7096c0b58d3c80af02e408e40538006014c716805b00ae02cc1ed80d281f7187c51c40d381ee352205ac0e104b205e204ac6250129016e05983d507b6014c00182ef05ea1b2407d80d301ea03dc05b801b1a9e36fc0b281731a7a357402d80b481f702cc1ea83db01a603d405b801b1b7e03dc65681711a9d006e2f382c90352067400d8e4d0bf60adc09f813b089903de30f803881e3189451c401b8bce06a40ce80f10035014e059805281e3115c2fd40538592014c078810501ed03c602982c9025614dc17282f7050203c207bc2f705ca14da078cc51059214dc1ed847f05ca184405d84b9081902a65db86191769014e00182c901e214dc35b83db07aa17a423f82e5147a18441fc80990b6610442458a5b05ea034c09881330bf6163421d820b043608740db8169010a004c029806b0c4a02a2029c05306c61054083405387aa0ccc18e81d700a503d6312823c81e30a940c3809881a70f4c312862313762cb40d88b9c8153273c18f8a4e813314dc7538e7c812b188c59640838c4a188c544407b846e058c07b839480f30cb4269841c80af0f0c30e8402806f37a401b4053949206444e24037836a14d2001c2c90142000c213803707aa317a026c0a3088900e601c80a3065d00e651280a713e9000e164803708160d2414382f7054614dc01c80510006058c0e3805709d6112c1ea83db00a6013202bc5e102a20cac03d84ca80070b2401b828705ee0a8c01c805108160d241ee83d502c6071c02680fd00061784266832a807300dc164828701660d2429b82f705520a9c15282a3081602540b181c700720e6402b84ed080e0f6431583e7087216641ea804d071a344202bc099065500e61ea83db08d6013407e810100f601e40698017007213b421c83d901060dc427d803f089236fa01cc5df00ae00e41478098812b00dc1ee805d87aa3852026c1fd1bfd00e601c85e0807b17ac1a282a0806f0d2416480370a6e0bd41d3803d09d6090402685fb07e61772026c4370ad617d45fd8406807b0d2429b83a7084e0f6c05981390bce08cc27985dd092613542bc841d007a39340d682ef01fa0394078862f17a6107a01ec4350866017201cc35d00720d8a01bc3490a6e00dc02683db07ba0e64225803d09d60a1c2ef404d8692071c01b83e1016614dc16482ef05ea03940b1804d07320fd401e85df0bba033426a841d01fa03ec19b80431cc501361f083d5009a014c19b802f035206740d384b517a60adc04a84eb0152126c27d8219086e0ff408386d501e218ba054c3d9019a177204ac2330736177402f800d0c5d014e02980fd020202a41a98002809b0f840b485e10352067404c82250afe13ec021843707f500de1a48537006e0e6402683dd05ea02540d481a7013212d4203834f06aa0f642dd8df508660e7204cc5df081e178204ac0e502c60bbc17a804d07ba0ecc1a481c70a6e00dc1cc81bb01660b2404a806b06b60d4407e810100f601e42ef86d1034616a41a283e901a61064155846d036e02140638647071102561ee8bd702ae13b4203834f07b2) (q (ReplayFast.packedGroup 6 0x2952150c62314050a7e4a889450232261a13bc27703de0b3c00985831e91046613482db02310a5e4af897d026e2542100c455040107e60a582691bb905b60f4826902d9005e13b801682db0b5c0b641af88a6092a0a3c477028d069616381ae830b11ec14b410b879a042a0a2c02f0349039614f814481a307ec072409381a207e2014c0930309000601480008537240c267890e85230b2c007814f0826142427583a2836f06dc4c0428588ea0d2a133c429068d091615d81370489098e5c480a51205091e1e0890a848b09a4264423b8c3e2812115c6e717b902067718e62804b14bc2968081004a0a6c1ff8d810632072a10fc5c9130d066e15884fa816307bc57a866d043e3a54756819a8057343c21d84330686192c2bc85e70bba17840158deb0c2602c428d849b09ee02f42e241db860a30320b0c285059e179c00b81da8223091c11f401f8b5a007a07fc0ff02c2275a00bc1ef15ea044400b41898456290a02bc2e306021844297852d0866015a088c111031108ae4a78e391165088e11186e2838b0f540e241fd8c4a188c5b641f5936201144c341d988de0c6a0e0c2eb0396073463b41278a5e16cc09341ad852201ea0cdc1ef038200bc11441838c46229a09cc625139d043e31281d881cb02ec00a807701ca043c23a83c902722564085809e827308ec04f410f802a01dc0728279021e264455c822b0c9613f40f9809e821f0b1c1a1841309fa043c04f81f307dd043e4ac826513350396163809f04f224fc05d89d9017e07cc6788a1480ef043c00a8139000601dc30f83c9030603940c8407785ca0d240018625033601dc05f88c08337100411d895c8307187c46280bf112904e60878015030604e41e94183835a03c40cd861f0306251a0d6c3490006068431280bf1285043e0d6810f0029016e035805a827f187c09f417d8c3e18945cf410f800605f4087822503fa07d2112c61f120507f623a814d0cba192471c861f157d07d630f8998821f05f4001834903ea043c0fe864f1c9e0dac31288fe83fb1894112417d800611d40fe817d051a05340ce865d0c9238e40d9c623036505f6163826104c60d0c209817d048a058a121c62304cd07f623f809703eb0d2400182db08ea0fc409d8e2d029a028c0be842a835b00540d6800303ea000c1a48343020e18644f089471152090c51241ad800606b40fac89b13ae24e41218a10835b03c423f809707a504e61a482fc816b187c4f0409d8156028c486405388b2114c49e404787aa0f0444e4015802a014c575804713c611d4311861f15e22bcc2e48963054a231c1ea84830db21b6c7278649008a38e45748241151d014e02380150692187c5794047802a18945774015813a00540fa861f035a116402989f51662192c1a181390336142c5858b2501be011c46c8afd01d602d20fac5ef035503de1e481fc80a706b402983d501ee116430f84c5152d06b630f8970802b188c04e81f501760a140d6801513e625bc46b83d505ae03ac22c817884b30b5c129c0eb02f108ce46b85c9119d07d604e82e5018b07940a940158bd20b1c57d80151b9208fc062844304a506b62bc8d0f03ee192c09c84330546142c12c81f50bb61344306409d835a025423a81b10d52116431288d516360f5424186d90db6192435382a1084e08cc04e8b12854b11642298966854325b471c8a92852339bc71c428f8c4a188c5a841f98ab607e213fc62312f909d630f897e84d70f5410142678c4a26ea131c4691a1e01e2130c4270686067a125c3d10905091627e80a880a30b340284185830a0dba10ac45908aa2652107c45908a6269a08ec11d0d6907ce0be80a8838b0f044864051850a15fc02882c50bc217740f981c483bf01841b38396807700ec73040dd88ca03720b6c0eb03be099a077c2e90b4e09fc0778260823307a40a5804501d6077a07cc0c31d920462006c00d001203e20b2c16d02e605946fd416d9b9605b46d14177841e08540b68177198908566fd816b19d5083e7158cd702de378a0f6c6b71bf2163a0a2c43b088605145f241af84ea07bc0f684f10bee134c187411788be07bc0aa822901aa157c08b415f81d6092c022415b82b60f5c284850f0ae2072c1784147877a0c9a032c46904ee07bc03282cf05d6160c0a3415b84be0f5c13185810a5e0bc2037c06f0a12143c21682450ae609aa037c469041e097c0d785830a5e01ba0a3c573028e072c4a482ad02b204b2040c52d0a5e02020a3c469028e0ab410a40c985d6053c0af80c90536056c0e582ad0041056e2b5815a82bf124c2978018828b051c30840df8af209fc0a240db82f6057c37a401781b6037c00b427d9b2e169c13f804b0bb901fe0f3807e84bb0bac1dd84331cea184429683be848337242d38d9704fe10cc2a9824084b7072c73a40b79b92169c6cb827f087a10cc297852d016e00842ba803b0bf1096621a850b075e17d41df855c847b3b24061423788c2141404886b511ea0d5a03bc0a3011a01dc31f42338c4a2c1a115c625172507f61ea88ca818b09d42d3840b1b2e031427c81fc844b23fc5c68abd0df6265210dc61f1129058e30f816281fb365c11f80fd0681086630f86231771082e485833f11d508061da838683fb3a9c29a84dd061d07de16685e90af2192c09c850b06ed00f6528803d14e506260c481c083b7) (ReplayFast.packedGroup 6 0xe3c030404388de06b2020c2391c720b9a012c46f04950066462829b1129003616b80eb02f1000602a802505ca000416480bb0112078c006842701a602cc1ed82411e4a0bd408285c9008200644998937125e24ec13480a71a9d006608280e10031010623781090082010c4f289e713d6270c4f4823906d20f7c134865918ba10c2021c2bd0086013405381f9139101360278d4f011a09a44e340439412281c053852906450106237815b00822c0c58683c715ed01060858b5902322982006c001004a0b2404481e3017601541438041001a0ee414f896e801b009417281e31e4a0a1c05d8055077200344f98a0d13a209a40a589f30166288c0538d3a801b0f54143846f069207ec059804d00862bec0068a5080870f5422c80e0801b09a40b680eb16b6059c0b78d291a66354c006805e808300946cb852307aa0ee4020896f128a26840c2842501c101066cb85a703f6116402189f31446029c020404388b2169c6cb81fb009a010602780850086008e2d38dc91b2e06f42ee86e909a2010401180cc809f391c1d6404383da1772020c433087a010c02083fa8003009400082cb05ca03942e48055069217a40fd8287009e0e4c05b80c9020a026c06983db02ba36fc03a80ff060601a412c81b680eb3454102820719ee348c2ba856b043a04a2034c1fb00d2056c124830305f2195432383c480d301a45608ab7078e2a9a034c26b026e01d2027c025019e000200cc5c9054a0802000c025069209e4237805507aa0ee4000804f01ba0f5400c81bb00d209644c34019850e012c18086130b2607c42ce843f003213f40768099043e032c4a840ed955a032c5224099857a1164135808b014a03e4539404f87aa0a1c23783491b2e169c13e804f01da026406ec94501af06b44ef40998376169c23781fb00d2268405280610db2393c0de8709052e047c073831080d30f540ad8ad101722e92000c055077200941a4827900d20264000895f055a25ba000c04d07aa11bc22c84c5152a1f445568ac906d60b6c08c818d1eaa14a40ef865d0de605fc324800101ae050a04cc10713e5012e296804b056a1772034cd97037a13440f2822f1d7a06fa02ac02501320b241a4809f03f602240f180690b92109c06980dd041211bc44f82df00a9037601280990692027c31182c90112078c03484270b9209040cd40698412188c2378025114e224c46b88b5023223c40778d971b9202cc48681c5013a148c21e89c10246056c3308901122e1a1c73680290386051c1d880dd029223dc19280f300d102660128349013e07ec104809902ea0b2c2e480c901a60f6c0ae8dbf030e056c0eb8880830f22ec09b88ac82eb02641048623004a0d2404f88a7112607140ad891704fa05ce12c88f082b711bc18340998c46009404c80cf859607940444099914e230c46b809584ca2432047c455011e056a012c025012a109c04c81e307b6034c70a4099804a0254213809907d60a9c31289f1143208e43278e7b05fe288204cc09505ca009408980bb08de109c072809907aa1894067842707b602cc0b98174819f1894067838482eb352400d82f501d236fa0b9c0a501462c4a074cd5d02e6353a067ca4f0216299a04cc025012a109c31288ff11aa048c485402581320a9c04a80250132033c312895d130a068c16b8f4f1dfa1974115868d08d207fc2af82450709033e04c82a701d2026401280950c4a068c067895d030e0854115850502b7307c65083c481d3026415380990c4a031e0d182a9036102660128095059602640d08e390116195433f8625144208dc50c841309fa030c4e74099813211640128095059607ec074862507aa056c04d83db04560eb432a8647022605740578d211b7e05d4063415b8c4a025c23f815b175202e456b415b88d207fc2af82cb0826142431280ad02b62b1c5558acf1e9e0bec32e852f0c920c0419c818882b738e4135864f014a393c0228b5e81d3026422c8025012a0b2c0fd80cf0136034c1ed862504560eb432a864704f634540ae80af088e031a067c2cb0826143c28480ce8133009404a81fb0132076407482e90341026617281331c5a119c04c853909ea0b62074c4590c4a0f540708a93162602e6052826a804b10041f5809503f6009404f8a3d0266119c23480b90c4a230411b88fe804b0b2c177802501a6104c2878509019e0f0410540cf84f60fb4095402585de0af422c847502b6082c31288ef118222cc11b81e904d203a409b80cb11fe033c48a859301aa0094180415b88b20b7c22c8249075a189448a815b04550bbe74e86251182099448540378c4a00da04ac2ef07e20f4c05d847507aa02541c8827b03fa090c1788044812b0fc41ea83d308ea02541b5824305e3393c36c807a82f318a4211817885df090c09d82ef07a508ce312823285df0fc4175c47505d30f540d642338c462ed2100c25912c9066e0ec809f0402066c4418887023221fa0cdc19b046603a4464419b8336046407488ac85cf092455b4201919a23ac08c88aa82bf07a416b815e8337226410088e880330e4c0cd801885c3189450041518c3e054216ec61f16850b3e30f8952859b0af4048850501f1033e067814284b70bac190824f1d161b84260825a823b116408e42c58c46187c5a942ad84ca2682155c62512f50aa6132895c854f18944a142a38c46)))) (q (q (ReplayFast.packedGroup 6 0x76c0d9403d80720004172803d00820f4c1a482790c460f544a28049024a03f44e880150166288c7928a0d014e052c69f404988de035a020c183007b00e400080410092049400a804f07aa00f40dd80e0807b013c000804100720124092801505ca0f540c8808508ea01b431180b306d6198473680a301fa3c94745828301c61b84190857f0426083409785e10422168c043810d00b600f4534404f8002010401c8049024a005407e800304f2188c45a88f1008a03ac330865f0d0e1a5c04e82d480930104001827908ea0b9401c82c700020fc4140838105ee00541b580a30106198432f86870d2e00940fe81a503de02cc1ea806d00d6303c0a2813c808311d4172803900820d240a982790092013c12d81110376188c0e284830db21b6c7278649008a07d471c8aac809f010417280c50071012602082e500720d240a982090092044402786230389013e13c862302e5012600080150c460254461404187e204ec12183d50406029411940398082017c000803900ba012421383d50006010402785c904ba101400a80b313f207641ed89fb13fa27dc053836905fe0f7c6038c0b0d49017602e804100bf000411d405d809e0d2401c8041000227544fe83d5008624d2027c04100020b82024c04100020a8201cc039008301041658049009e017421383d50002041407080a100290176024800100ba09d430f83d5154a080c05282dc80bb010402e804f009200041a480b701920f54034805f16662cfc1818f5480d3255454c8a9b078e2a7202fc04312ee25cc1db897480bb0124000801506d61974324805d000209d471c861f1549017602080cf009f017c020804f084e0f6c0f1805d0091013e027804900020bac155406188ea06b202fc049008211d4000801500be109c0d3810b0555017e0248001002a0dac32e8649009e38e4155404f80021894550404980820b2c00086250c3e238c47388850112012400a81e30192237445b823711b501260008049116e109c46e812311b50126000826511b9010600082c5051e0124164804103c60222020c001058a0a3c02482a30082005423a82db01460d2413c836b0cc21a1c32f8697004a013c1ea86f31b2e148c0e1816702d6064404280b31b92110c6cb85230b4e0b2417285e9050e036c15b85dd004618d4699404f8002013a024c04900820004162828f069209e413f83d50085013e3118b36809300043118aa28083000431188e48073000444b402581d60b52000c001007201040b182870722009430f8960804b0104012800102c6017c16581fb00720a1c1c8815d059e012409b804f07aa190202fc0010369013e30f80250596104c27e80010082058c0078039059e04dc15d81fb050e0e440ae85c9009e01241ea8dbf00be0dfc14883dc80bf11d422984830db21b6c727867b008a06544c4829302b216ac6bb81208083009401c80490002017c14385c90722018403480b50002187c02086550c8e2afc04683c5159501a6024805f050e0e4401285c900c20104329868f0caa19fc32382bd0002022c03480d901020f3c30f8074810304dc061819309fa0a5421782d880eb022c22c800107aa13141e28263059a29d2034c04900be0a1c1c880250b920b2c03081fb02ba01a403a83cb01f5018601285c9050e01241658001001e11a42fe855f0102018412480ad0c9e19241688e4f0db60a442d485df09aa107407380b508ea19bc0d78ab48103009416584690bfa157c20984fd0b920a1c0248001011638e4054864f0caa19241498e4f0cfe1b6c06183cf04aa30b403a80ad035e08d41488a5c80eb000414c405f88b200941658049000203d402f817d0472193c72782cd033e02ec1c8827b02a20114078405f8002104c21384fd033e022c11e8e38807300e430f80250002058c2e4804f08a601244b8894700ab0f54070404f8002187c4d5403980920094000804f0b92017c01c80550c3e092432486db08b201d41ea89e10006093424140758492193c727845906d603dc54b815b01750156000834d00aa01a411c864f1c9e053420440698002187c5c74039800200e430f89f5017e286a01cce390c9e393c1b5861f01ee116400080390989017e012804f0b920a1c1658001084e003c209814f08d214242fe855f00be018405682d107b2177c0f284d505ee107416980e7050a02d2030c0010c3e2b4a02fc025059611a42fe855f082613f402785c9050e01240f98e390ca6192436286db00aa02b402f8267035d017e000861f16020a4459240558002187c58e404f8092009416580010352013c0be82390c9e393c1b580f0809f0004209842709fa07cc0cf4049804a000403c8231050e0b2c0fd821b00920e4402a815d009e089406983db1b7e047409b88aa809f000403c80250596018c10d85c9009e09243278e4f050e003c20984690bfa157c056809f052216a42ef864d09aa0e8420e80e7050a19bc16b88f280ab00040e340498002086c000802500f2172402782490c9e393c30f8048809f00042104025800200940d9402983aa3d3c10c402580020a340988287004a0e440ce82fd01720862012c00105fa11d422c828d026206ac0a6865d1c9e192436c8239028638e41d68249027e03540ce8085083602ec012833106263d7c04083e307ca02cc2868345080e00a42ef82b309be0d82026c4550302) (q (ReplayFast.packedGroup 6 0xb040108017006e04dc13780c10016008c01f85c9001e053c2848271007a12540cb855f01b209240f38a58804300b4018802b008609a4136803700460d0c01f823700510076003801f009e007c00a802b003a009c0f1803105ea00042f48033006a00dc1638021008607bc08881cf034a0592010c2e303c600c400f8033006a00dc161826d0046093c01e804d0072117406a8021045a19742af8d74806b04dc13782690046010c13e8d97007a074c2b2816500b212c46e64033806a00cc01b4035804e0b1c01a86bf057200e401d81ef067612dc114403b8b26027c0f180530652010c2e080eb05ae093c6b3803c806b0b1c0f181d3038200d40ab84b71da500ce0f1826f04d2008c02180331b2d0056179801480670ca40e58035096e178200ac02b002a00dc0f180310066007c3108023003a0bd400081371b62014c194836d004e0b8c0228349013e00ec6d78035095e0ae46cb81290072164c03f8042807714741b6854d0a8236fc6d9838b070600ec0e68609089e169c04982b68067007417a800103c600c40158015006e04dc6d880450066008c08981028067032401f803300590116014801b0c3614940118db30512134426c85de802b00ac00e802705ea0004163801502aa08b402285790b06161401e82c70012006c00981c10d7e027a022c2f500020b1c00a822703ce08b42af8155008600740f18031003e178c1618039005a011c16b8463051617cc37e8e4f0d3e01140c7809f1b6212dc73086170d7e006a00ac0d5002a013600f802d05c600e4176804d0c2e193c00d8e4f0041005600a82c705ea078c016803104e200fc04d80911a2d005601680e3007a117c16381e300020bd400e805101aa00ac013803105c6088c0bd81c903160054048803f00aa18541a180090202006c089815680ab040408a4051855e179c2f68c670c2a08a2017c617003d008673f8111013e0114021401d83c600c427e80510a06007c1658412802f005c0aa40198c36006a00ac2c102360662000c2f5001a078c00086b306e61c246f8802b002a05dc0e9814105b2007c31086170046365c00d401580620144281801f0596095a000c015005a006400a801f03c600c4000813505c6188430b802300363a2c1c980c1007e097c01084bf0a0d006600a8135058e00040f180310017104c01f80c10059000600a80010036002c30b801880170054000801b03c600c409a802d018200fc1a180098c36008a000c4fd0002009c0f180150062384400484bb058e00bc09a81c10d7e027c005802d018200fc02a8065003a1aa4009803c80ab0b8c19480530562078405e894a80a712247814051807e1414018404f8c2e006a026c015003201263108022800300040394047800201c2021c00111d9010600088d2807f000447e403d8002244a01cc001114500de00088e08063000445f402d8002223a015c001116100a6000890880470004491401f8002249200dc001124d00660008378802b00040164013800200b4451892300fa23b2003c001000e234a006c001000d000e13d82c9004500060018039002a0d0c00080130c9613f4006861f1436251c046804d14490056000800d01e1004e000800d00c50006001803900260d0c06980030072004c3258343002a00041c08283001a058404d84fd0c3e00644b08999011e268a00cc019011a0f6c68a801b155e3d54565401b811a38e411b80c10caa29d40b88da880332afc1318202800300e400a80030026343c2288001003d005601c8013002a000c00683810686192c27e861f0031005601c8003002600341a182250792000c01c8013001a000403b8015003609cc325850b01be0b6c0688d0f08a2187c12988f280370a0c015401388ea003401c8003000201e414081630026067c130839102fa042c00a4013801a01e41ea800d00f201840b1400d800600e417280e50502088400e800d07d6004c1398391084e006c60083d50272000400a80b307b636fc08780e8802700e4001801d001a0a9c1f586a900a6068471c86490db600a4023801303b2120a014c0390006007400682a707d6068471c86a900a60004068801508de07cc2a582de803b0b9414081f7069200aa006c00300720b9407282c7005200c402b83810b260074006803700de034c00940378c4a2b5c5b289af0d822ea2009c11307020a0411082e501ca0b1c716812700de14b40e081d3025a0f6c00984bb02d23624057400d87aa00e400186a90c4a083c23a8483001a1b6c4c2837d155500c6014800300721aa400080150062109c0f580d301c100c60148001002a0dac72786d908ea0f54312807b018d00a60018029084e034c01c802905020e44104847509061b6472780368053000c01c828104420b9407282c705de044c014809f1c5a049c037852d0382074c09680d307b6004c25d8169006222ca014c039058e000c17280e505de015c00e80290c4a091a014c20908ea120c36c86251c9e0114477401d84ee07bc19d4003807a0bf401c801d007a04c4146800300a206ec0008125003f015400a401d807200f41468131033a010400e841b03661bec3278e4f007e09e400f8028807f00e401e828d02620674020801d08360b8c0d986fb0c9e393c04582c105060b1c1ef8043008a0ecc1e581d5027e02c408b8bf1007e0742020c039007a0a3400080d1002a) (ReplayFast.packedGroup 3 0x48c0188427007d000e001803f0072003c0918028801f000c01f802d00820a1c1c8800b805208dc018400380160d2404f82e5050e00e40168003037203241c88001003e00c404481530a060a7401b800f007a09f40258043060207742c9814902bd003e1248703057d000e0058349013e0a1c0148039005a010429489c10156099432e86610cbe00c432486870d2e109c00f802b07ee02140e180250292010c2d3823f1b2e177400181ec801700e400d800f0082185c00f84270015003e00d81b900020b8c29582cb005d002e01882650051001e024801e80030034003801d0596179c00a81e3006200ac17a8001005a))) (q (ReplayFast.packedGroup 2 0x10c01b8067007a0054011846702660062004c001147a006c00180088003000c01180010031001e00c802280030b942f4809f0072000c0078037000e1aa4072803d0026094405e800102f6063401440078006001a007c09f0006008c00780158c42007a007c003004600e419f8043059600a4095800104ca) (q (ReplayFast.packedGroup 1 0x4004800f000e0b9423f86110b5e16cc7168523003e03942f38043004609cc1d78c010396004401582d90082085c002400f805a000c00080090046) (ReplayFast.packedGroup 0 0x6800100060122000c001000600b400f800708fe025c01f800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22527 : (runProg 6 (evenMask 217) (s22527,get4 s22527 0) p22527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  intro h24 h44 h56 h64 h72 h76 h80 h84 h96 h103 h108 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4440 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1311,(R Z5244 u79 79),Z1311,Z1311⟩,⟨Z2187,Z6120,Z2187,Z2187⟩,⟨Z3209,(R (R (R Z7636 u24 24) u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4753 u72 72) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 (R u76 Z1451 76) 96),(R Z5407 u84 84),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z6606,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,Z3533⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4874 u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5550,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u56 Z2748 56),(R (R Z6952 u44 44) u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3875⟩,⟨⟨Z1065,(R Z5129 u78 78),Z1065,Z1065⟩,⟨Z1948,Z5787,Z1948,Z1948⟩,⟨Z2989,Z7323,Z2989,Z2989⟩,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1348,(R (R Z5289 u79 79) u103 103),Z1348,Z1348⟩,⟨(R u45 Z2297 45),(R (R Z6266 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u56 Z3275 56) 64),(R (R Z7705 u44 44) u108 108),(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩,⟨⟨Z302,(R (R Z4778 u72 72) u79 79),Z302,Z302⟩,⟨(R u93 Z1488 93),Z5440,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2518 113),Z6694,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3591⟩,⟨⟨(R Z747 u16 16),(R Z4893 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1762,Z5574,Z1762,Z1762⟩,⟨(R Z2786 u120 120),Z7010,(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R Z4000 u72 72)⟩,⟨⟨Z1125,(R (R Z5170 u78 78) u103 103),Z1125,Z1125⟩,⟨Z1980,Z5816,Z1980,Z1980⟩,⟨Z3029,Z7495,Z3029,Z3029⟩,(R Z4256 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4624 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1375,(R (R Z5322 u84 84) u112 112),Z1375,Z1375⟩,⟨(R u109 Z2320 109),(R (R Z6422 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3361,(R (R Z7800 u44 44) u108 108),Z3361,Z3361⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4810 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1508 29),(R Z5481 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2558 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3684⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5068 u78 78) u79 79) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1824,(R (R Z5627 u103 103) u112 112),Z1824,Z1824⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7101,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩,(R Z4048 u72 72)⟩,⟨⟨(R Z1170 u24 24),(R (R Z5193 u79 79) u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u56 Z2038 56),Z5852,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3049,(R (R Z7546 u44 44) u108 108),Z3049,Z3049⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4688,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1409,(R Z5383 u84 84),Z1409,Z1409⟩,⟨(R u45 Z2338 45),(R (R Z6508 u44 44) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3464⟩,⟨⟨(R u76 Z500 76),(R (R Z4833 u72 72) u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5502 u112 112),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2616 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3773⟩,⟨⟨(R Z986 u84 84),(R Z5101 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1868 u108 108),(R Z5688 u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2959,(R (R Z7156 u44 44) u108 108),Z2959,Z2959⟩,(R (R Z4171 u78 78) u112 112)⟩,⟨⟨Z1200,(R Z5221 u79 79),Z1200,Z1200⟩,⟨(R u109 Z2110 109),(R (R Z6004 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7582,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4451 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1323,(R (R Z5250 u79 79) u103 103),Z1323,Z1323⟩,⟨(R Z2211 u44 44),Z6138,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3254,(R Z7640 u24 24),Z3254,Z3254⟩⟩,⟨⟨Z259,(R (R (R Z4760 u72 72) u78 78) u103 103),Z259,Z259⟩,⟨(R u29 Z1468 29),(R Z5415 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2506 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3542⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4878 u72 72) u103 103) u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1712,Z5557,Z1712,Z1712⟩,⟨Z2768,Z6960,Z2768,Z2768⟩,Z3881⟩,⟨⟨(R u93 Z1082 93),(R Z5137 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1963,(R Z5795 u103 103),Z1963,Z1963⟩,⟨Z2994,(R Z7334 u24 24),Z2994,Z2994⟩,(R Z4232 u79 79)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4584,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1355,(R Z5297 u79 79),Z1355,Z1355⟩,⟨(R u45 Z2302 45),Z6358,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3320,(R (R Z7715 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z314,(R (R Z4783 u72 72) u79 79),Z314,Z314⟩,⟨(R u93 Z1492 93),(R Z5449 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2528 49),(R Z6736 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4901 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1788,(R Z5579 u112 112),Z1788,Z1788⟩,⟨(R u56 Z2797 56),Z7057,(R u56 Z2797 56),(R u56 Z2797 56)⟩,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨Z1134,(R Z5176 u78 78),Z1134,Z1134⟩,⟨Z1996,(R Z5825 u103 103),Z1996,Z1996⟩,⟨Z3033,(R Z7506 u24 24),Z3033,Z3033⟩,(R (R Z4282 u84 84) u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4640 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1383,(R Z5330 u84 84),Z1383,Z1383⟩,⟨(R u109 Z2324 109),(R Z6449 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3397⟩,⟨⟨(R u1 Z408 1),(R Z4814 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z5486 u103 103),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u49 Z2588 49),(R Z6821 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3716⟩,⟨⟨Z936,(R (R (R Z5080 u78 78) u84 84) u103 103),Z936,Z936⟩,⟨Z1831,(R Z5638 u112 112),Z1831,Z1831⟩,⟨(R u56 Z2852 56),(R Z7110 u24 24),(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R (R Z4126 u78 78) u84 84)⟩,⟨⟨Z1175,(R (R (R Z5200 u79 79) u84 84) u103 103),Z1175,Z1175⟩,⟨(R u56 Z2044 56),Z5860,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u64 Z3057 64),(R (R Z7550 u44 44) u108 108),(R u64 Z3057 64),(R u64 Z3057 64)⟩,(R Z4352 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z4704 u112 112),Z139,Z139⟩,⟨Z1415,(R Z5388 u84 84),Z1415,Z1415⟩,⟨(R u109 Z2363 109),Z6518,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3496⟩,⟨⟨Z525,(R Z4840 u72 72),Z525,Z525⟩,⟨(R u93 Z1592 93),Z5509,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2652,(R (R Z6866 u44 44) u108 108),Z2652,Z2652⟩,Z3823⟩,⟨⟨Z993,(R Z5109 u78 78),Z993,Z993⟩,⟨(R u45 Z1873 45),(R Z5700 u112 112),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2972,(R (R Z7208 u44 44) u108 108),Z2972,Z2972⟩,(R Z4182 u78 78)⟩,⟨⟨(R u29 Z1255 29),(R (R Z5227 u79 79) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z6052,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7590 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R Z4404 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4464,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1330,(R (R Z5277 u79 79) u103 103),Z1330,Z1330⟩,⟨Z2232,Z6148,Z2232,Z2232⟩,⟨(R Z3260 u128 128),(R Z7652 u24 24),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z267,(R (R Z4765 u72 72) u78 78),Z267,Z267⟩,⟨(R u29 Z1473 29),(R Z5426 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2510 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3568⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4883 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1736,(R (R Z5561 u103 103) u112 112),Z1736,Z1736⟩,⟨Z2778,(R (R (R Z6975 u24 24) u44 44) u108 108),Z2778,Z2778⟩,(R (R Z3980 u72 72) u78 78)⟩,⟨⟨Z1114,(R Z5159 u78 78),Z1114,Z1114⟩,⟨Z1969,(R Z5802 u112 112),Z1969,Z1969⟩,⟨Z2998,Z7350,Z2998,Z2998⟩,(R Z4244 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4599,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1360,(R (R Z5304 u79 79) u112 112),Z1360,Z1360⟩,⟨(R u45 Z2312 45),(R (R Z6374 u44 44) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3328,(R (R Z7734 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4794 u72 72) u84 84) u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1496 93),(R Z5468 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2550 113),Z6793,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5058 u78 78) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1813 u103 103),Z5586,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7083 u24 24),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R (R Z4031 u72 72) u112 112)⟩,⟨⟨Z1142,(R Z5181 u78 78),Z1142,Z1142⟩,⟨Z2002,(R (R Z5830 u103 103) u112 112),Z2002,Z2002⟩,⟨Z3038,Z7517,Z3038,Z3038⟩,(R (R Z4296 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4648 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1395,(R Z5338 u84 84),Z1395,Z1395⟩,⟨Z2329,(R (R (R Z6466 u24 24) u44 44) u108 108),Z2329,Z2329⟩,Z3452⟩,⟨⟨(R u65 Z452 65),(R Z4820 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1535 93),Z5492,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2602 113),Z6831,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3735⟩,⟨⟨Z959,(R (R Z5086 u78 78) u84 84),Z959,Z959⟩,⟨Z1851,Z5650,Z1851,Z1851⟩,⟨(R u49 Z2895 49),(R (R Z7121 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4142 u78 78)⟩,⟨⟨Z1180,(R (R Z5206 u79 79) u84 84),Z1180,Z1180⟩,⟨Z2048,Z5872,Z2048,Z2048⟩,⟨Z3067,(R Z7568 u24 24),Z3067,Z3067⟩,Z4361⟩⟩,⟨⟨⟨Z153,Z4724,Z153,Z153⟩,⟨(R Z1437 u12 12),(R (R Z5394 u84 84) u103 103),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2384 45),Z6548,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3508⟩,⟨⟨(R u76 Z542 76),(R Z4847 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5519,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R (R Z2676 u84 84) u120 120),Z6895,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3847⟩,⟨⟨Z1003,(R Z5114 u78 78),Z1003,Z1003⟩,⟨(R u109 Z1917 109),Z5707,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2978,Z7244,Z2978,Z2978⟩,(R Z4188 u78 78)⟩,⟨⟨(R u93 Z1286 93),(R Z5232 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2158 u44 44),(R (R Z6074 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u64 Z3169 64),(R (R Z7612 u44 44) u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4494 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1341,(R Z5282 u79 79),Z1341,Z1341⟩,⟨(R Z2237 u108 108),(R (R Z6206 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u64 Z3267 64),(R Z7665 u24 24),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4772 u72 72) u79 79),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1484 93),Z5431,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2514 113),Z6664,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3577⟩,⟨⟨(R Z695 u16 16),(R Z4888 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1755,(R Z5567 u112 112),Z1755,Z1755⟩,⟨(R Z2782 u120 120),Z6986,(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R Z3990 u72 72)⟩,⟨⟨(R Z1119 u24 24),(R Z5164 u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1973,(R Z5809 u112 112),Z1973,Z1973⟩,⟨Z3018,Z7368,Z3018,Z3018⟩,(R Z4250 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1368,(R Z5311 u79 79),Z1368,Z1368⟩,⟨(R u109 Z2316 109),Z6405,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3339,Z7770,Z3339,Z3339⟩⟩,⟨⟨Z354,(R Z4804 u72 72),Z354,Z354⟩,⟨Z1500,Z5475,Z1500,Z1500⟩,⟨(R u113 Z2554 113),Z6800,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3672⟩,⟨⟨Z906,(R (R Z5064 u78 78) u79 79),Z906,Z906⟩,⟨Z1818,Z5615,Z1818,Z1818⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7095 u24 24),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R Z4042 u72 72)⟩,⟨⟨Z1148,(R (R Z5186 u78 78) u112 112),Z1148,Z1148⟩,⟨Z2034,(R Z5837 u103 103),Z2034,Z2034⟩,⟨Z3045,(R (R Z7532 u44 44) u108 108),Z3045,Z3045⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4671,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1404,(R Z5360 u84 84),Z1404,Z1404⟩,⟨(R u45 Z2333 45),(R Z6480 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3458⟩,⟨⟨Z478,(R Z4825 u72 72),Z478,Z478⟩,⟨(R u29 Z1566 29),Z5497,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2612 113),Z6836,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3758⟩,⟨⟨Z980,(R Z5096 u78 78),Z980,Z980⟩,⟨Z1860,Z5673,Z1860,Z1860⟩,⟨(R u113 Z2934 113),(R (R Z7138 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4163 u78 78)⟩,⟨⟨Z1193,(R Z5216 u79 79),Z1193,Z1193⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5978,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3093,(R Z7573 u24 24),Z3093,Z3093⟩,Z4366⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4731,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1443,(R Z5401 u84 84),Z1443,Z1443⟩,⟨(R u45 Z2395 45),(R (R Z6576 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3527⟩,⟨⟨(R Z564 u79 79),(R (R Z4868 u72 72) u103 103),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5527 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2720 113),Z6946,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3866⟩,⟨⟨(R Z1011 u24 24),(R (R Z5122 u78 78) u112 112),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1937,(R Z5780 u112 112),Z1937,Z1937⟩,⟨Z2985,(R (R Z7313 u44 44) u108 108),Z2985,Z2985⟩,(R Z4200 u79 79)⟩,⟨⟨Z1304,(R (R Z5239 u79 79) u103 103),Z1304,Z1304⟩,⟨(R Z2183 u108 108),Z6094,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3205 u128 128),(R (R Z7616 u44 44) u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩,Z4419⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4447,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1315,(R Z5245 u79 79),Z1315,Z1315⟩,⟨(R Z2188 u108 108),Z6126,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3211,(R Z7637 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z244,(R (R Z4754 u72 72) u78 78),Z244,Z244⟩,⟨(R u96 Z1452 96),(R (R Z5409 u84 84) u112 112),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6630 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3536⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4875 u72 72),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5552,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u56 Z2749 56),Z6954,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3878⟩,⟨⟨(R u93 Z1070 93),(R (R Z5133 u78 78) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1953,Z5788,Z1953,Z1953⟩,⟨Z2990,(R (R Z7325 u44 44) u108 108),Z2990,Z2990⟩,(R (R Z4223 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4510,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1352,(R (R Z5290 u79 79) u103 103),Z1352,Z1352⟩,⟨(R u45 Z2298 45),Z6350,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7706,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨Z308,(R (R (R Z4779 u72 72) u79 79) u112 112),Z308,Z308⟩,⟨(R u93 Z1489 93),Z5441,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2519 113),(R Z6719 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3593⟩,⟨⟨(R Z748 u16 16),(R (R Z4895 u72 72) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1763,Z5575,Z1763,Z1763⟩,⟨Z2787,Z7013,Z2787,Z2787⟩,(R Z4002 u72 72)⟩,⟨⟨Z1131,(R (R Z5171 u78 78) u103 103),Z1131,Z1131⟩,⟨Z1983,(R (R Z5818 u103 103) u112 112),Z1983,Z1983⟩,⟨Z3030,Z7496,Z3030,Z3030⟩,(R Z4258 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4627 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1380,(R Z5324 u84 84),Z1380,Z1380⟩,⟨(R u109 Z2321 109),Z6426,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3392⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4811 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1509 29),(R Z5482 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2576 49),Z6812,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3688⟩,⟨⟨(R Z931 u84 84),(R (R Z5070 u78 78) u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1825,(R Z5631 u103 103),Z1825,Z1825⟩,⟨(R u56 Z2846 56),Z7102,(R u56 Z2846 56),(R u56 Z2846 56)⟩,(R (R Z4122 u78 78) u79 79)⟩,⟨⟨(R Z1171 u24 24),(R (R Z5194 u79 79) u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2039,(R Z5854 u112 112),Z2039,Z2039⟩,⟨Z3050,(R (R Z7547 u44 44) u108 108),Z3050,Z3050⟩,(R Z4349 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4698 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1410,(R Z5384 u84 84),Z1410,Z1410⟩,⟨(R u45 Z2339 45),Z6510,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3465⟩,⟨⟨(R u76 Z501 76),(R Z4835 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5506,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2617 113),(R (R Z6856 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3793⟩,⟨⟨Z988,(R Z5102 u78 78),Z988,Z988⟩,⟨(R Z1869 u108 108),(R Z5693 u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2962,(R Z7203 u24 24),Z2962,Z2962⟩,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R u96 Z1229 96),(R Z5222 u79 79),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u109 Z2115 109),Z6006,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7583,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R Z4401 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4452 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1327,(R (R Z5253 u79 79) u112 112),Z1327,Z1327⟩,⟨(R Z2212 u44 44),Z6139,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3256,(R Z7641 u24 24),Z3256,Z3256⟩⟩,⟨⟨Z261,(R (R Z4761 u72 72) u78 78),Z261,Z261⟩,⟨(R u29 Z1469 29),(R Z5416 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2507 113),(R (R Z6638 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3563⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4880 u72 72) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1723,Z5558,Z1723,Z1723⟩,⟨Z2769,(R (R Z6964 u44 44) u108 108),Z2769,Z2769⟩,Z3885⟩,⟨⟨(R u93 Z1083 93),(R (R Z5152 u78 78) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1964,(R Z5797 u112 112),Z1964,Z1964⟩,⟨Z2995,(R Z7335 u24 24),Z2995,Z2995⟩,(R (R Z4234 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4588,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1356,(R Z5300 u79 79),Z1356,Z1356⟩,⟨(R u45 Z2303 45),Z6360,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3321,Z7718,Z3321,Z3321⟩⟩,⟨⟨Z320,(R (R (R Z4791 u72 72) u84 84) u103 103),Z320,Z320⟩,⟨(R u93 Z1493 93),Z5451,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2530 49),Z6737,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4902 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1789,(R Z5580 u112 112),Z1789,Z1789⟩,⟨Z2803,Z7059,Z2803,Z2803⟩,(R Z4022 u72 72)⟩,⟨⟨Z1135,(R Z5177 u78 78),Z1135,Z1135⟩,⟨Z1998,(R Z5826 u103 103),Z1998,Z1998⟩,⟨Z3034,(R Z7507 u24 24),Z3034,Z3034⟩,(R (R Z4293 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4642 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1386,(R Z5334 u84 84),Z1386,Z1386⟩,⟨(R u109 Z2325 109),(R Z6456 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3399⟩,⟨⟨(R u1 Z415 1),(R Z4817 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5487 u103 103),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u49 Z2589 49),(R (R (R Z6822 u24 24) u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3719⟩,⟨⟨Z941,(R (R Z5082 u78 78) u84 84),Z941,Z941⟩,⟨Z1834,(R Z5644 u112 112),Z1834,Z1834⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (R (R Z7111 u24 24) u44 44) u108 108),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩,(R Z4130 u78 78)⟩,⟨⟨Z1177,(R (R Z5202 u79 79) u84 84),Z1177,Z1177⟩,⟨Z2045,(R Z5866 u112 112),Z2045,Z2045⟩,⟨(R u64 Z3059 64),Z7552,(R u64 Z3059 64),(R u64 Z3059 64)⟩,Z4358⟩⟩,⟨⟨⟨Z141,(R Z4706 u112 112),Z141,Z141⟩,⟨Z1417,(R (R Z5390 u84 84) u103 103),Z1417,Z1417⟩,⟨(R (R Z2381 u78 78) u112 112),Z6540,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3498⟩,⟨⟨Z531,(R (R Z4841 u72 72) u103 103),Z531,Z531⟩,⟨(R u93 Z1594 93),Z5515,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2662,Z6869,Z2662,Z2662⟩,Z3827⟩,⟨⟨Z997,(R (R Z5110 u78 78) u112 112),Z997,Z997⟩,⟨(R u45 Z1879 45),(R Z5701 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2973,Z7216,Z2973,Z2973⟩,(R Z4183 u78 78)⟩,⟨⟨(R u29 Z1266 29),(R Z5228 u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2136,Z6058,Z2136,Z2136⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7598 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4466,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1332,(R Z5278 u79 79),Z1332,Z1332⟩,⟨Z2233,Z6158,Z2233,Z2233⟩,⟨(R Z3261 u128 128),(R (R (R Z7653 u24 24) u44 44) u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z283,(R (R Z4766 u72 72) u78 78),Z283,Z283⟩,⟨(R u29 Z1474 29),Z5428,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2511 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3569⟩,⟨⟨(R Z692 u16 16),(R (R Z4884 u72 72) u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1749,(R Z5563 u103 103),Z1749,Z1749⟩,⟨Z2779,(R Z6977 u24 24),Z2779,Z2779⟩,(R (R Z3982 u72 72) u79 79)⟩,⟨⟨(R Z1116 u24 24),(R (R Z5160 u78 78) u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1970,Z5804,Z1970,Z1970⟩,⟨Z2999,Z7364,Z2999,Z2999⟩,(R Z4246 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4604 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1362,(R (R Z5305 u79 79) u112 112),Z1362,Z1362⟩,⟨(R u109 Z2313 109),(R (R Z6376 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3333,(R (R Z7741 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4796 u72 72) u84 84),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1497 93),Z5471,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2551 113),(R Z6794 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3647⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5059 u78 78) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1814 u103 103),Z5592,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2835 u120 120),Z7084,(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z1143,(R Z5182 u78 78),Z1143,Z1143⟩,⟨Z2030,(R (R Z5831 u103 103) u112 112),Z2030,Z2030⟩,⟨Z3042,Z7518,Z3042,Z3042⟩,(R Z4306 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4651,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1400,(R (R Z5347 u84 84) u112 112),Z1400,Z1400⟩,⟨(R u45 Z2330 45),(R (R (R Z6468 u24 24) u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3454⟩,⟨⟨Z455,(R (R Z4821 u72 72) u112 112),Z455,Z455⟩,⟨Z1553,Z5493,Z1553,Z1553⟩,⟨(R u113 Z2603 113),(R (R Z6832 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3738⟩,⟨⟨Z960,(R (R Z5087 u78 78) u84 84),Z960,Z960⟩,⟨Z1854,Z5652,Z1854,Z1854⟩,⟨(R u113 Z2921 113),Z7122,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4143 u78 78)⟩,⟨⟨Z1181,(R (R Z5207 u79 79) u84 84),Z1181,Z1181⟩,⟨(R u56 Z2049 56),Z5954,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u64 Z3070 64),(R Z7570 u24 24),(R u64 Z3070 64),(R u64 Z3070 64)⟩,Z4362⟩⟩,⟨⟨⟨Z160,Z4727,Z160,Z160⟩,⟨(R (R Z1439 u12 12) u32 32),(R (R Z5395 u84 84) u103 103),(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u45 Z2385 45),Z6552,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3510⟩,⟨⟨(R u76 Z546 76),(R Z4848 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5520,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6905 u24 24),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3854⟩,⟨⟨Z1004,(R Z5115 u78 78),Z1004,Z1004⟩,⟨Z1931,(R Z5753 u103 103),Z1931,Z1931⟩,⟨Z2979,Z7307,Z2979,Z2979⟩,(R (R Z4190 u79 79) u84 84)⟩,⟨⟨(R u93 Z1287 93),(R Z5233 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2159 u44 44),Z6080,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3183,(R (R Z7613 u44 44) u108 108),Z3183,Z3183⟩,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4496 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1342,(R Z5284 u79 79),Z1342,Z1342⟩,⟨(R Z2238 u108 108),Z6238,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R (R (R Z7668 u24 24) u44 44) u108 108),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4775 u72 72) u79 79),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1485 93),Z5434,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2515 113),Z6668,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3581⟩,⟨⟨Z696,(R (R Z4889 u72 72) u112 112),Z696,Z696⟩,⟨Z1756,Z5569,Z1756,Z1756⟩,⟨(R Z2783 u120 120),Z6987,(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z3994 u72 72)⟩,⟨⟨(R Z1121 u24 24),(R (R Z5166 u78 78) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1974,(R Z5810 u112 112),Z1974,Z1974⟩,⟨Z3025,(R Z7489 u24 24),Z3025,Z3025⟩,(R Z4251 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1369,(R Z5312 u79 79),Z1369,Z1369⟩,⟨(R u109 Z2317 109),Z6406,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3341,(R (R Z7797 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z357,(R Z4806 u72 72),Z357,Z357⟩,⟨(R u29 Z1505 29),(R Z5476 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2555 113),Z6801,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3674⟩,⟨⟨Z926,(R (R (R Z5065 u78 78) u79 79) u103 103),Z926,Z926⟩,⟨Z1819,(R Z5620 u112 112),Z1819,Z1819⟩,⟨(R u56 Z2841 56),Z7096,(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z4043 u72 72)⟩,⟨⟨Z1164,(R Z5190 u78 78),Z1164,Z1164⟩,⟨Z2035,(R Z5844 u112 112),Z2035,Z2035⟩,⟨Z3046,Z7535,Z3046,Z3046⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4676 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1406,(R Z5362 u84 84),Z1406,Z1406⟩,⟨(R u45 Z2334 45),Z6498,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3460⟩,⟨⟨(R u76 Z488 76),(R Z4829 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1567 29),Z5498,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2613 113),Z6840,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3759⟩,⟨⟨(R Z983 u84 84),(R (R Z5097 u78 78) u112 112),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1863,(R Z5675 u112 112),Z1863,Z1863⟩,⟨(R u113 Z2939 113),(R (R Z7145 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4164 u78 78)⟩,⟨⟨Z1195,(R (R Z5217 u79 79) u112 112),Z1195,Z1195⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),Z5986,(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,⟨(R Z3100 u128 128),(R Z7576 u24 24),(R Z3100 u128 128),(R Z3100 u128 128)⟩,Z4367⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4732,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u96 (R u76 Z1445 76) 96),(R Z5402 u84 84),(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u45 Z2397 45),Z6584,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3528⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4870 u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5530,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2731,(R Z6947 u24 24),Z2731,Z2731⟩,Z3868⟩,⟨⟨Z1042,(R Z5124 u78 78),Z1042,Z1042⟩,⟨Z1943,(R Z5781 u112 112),Z1943,Z1943⟩,⟨Z2986,Z7314,Z2986,Z2986⟩,(R Z4202 u79 79)⟩,⟨⟨Z1307,(R Z5240 u79 79),Z1307,Z1307⟩,⟨(R Z2184 u108 108),Z6106,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3206 u128 128),Z7618,(R Z3206 u128 128),(R Z3206 u128 128)⟩,Z4420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4449 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1321,(R Z5246 u79 79),Z1321,Z1321⟩,⟨Z2209,Z6132,Z2209,Z2209⟩,⟨(R u64 Z3216 64),(R Z7638 u24 24),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z247,(R (R Z4755 u72 72) u78 78),Z247,Z247⟩,⟨(R u76 Z1455 76),(R (R Z5410 u84 84) u112 112),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u49 Z2492 49),(R (R Z6632 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3538⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4876 u72 72) u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5554 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u56 Z2750 56),Z6957,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3879⟩,⟨⟨(R u93 Z1076 93),(R Z5135 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1957,(R (R Z5791 u103 103) u112 112),Z1957,Z1957⟩,⟨Z2991,(R Z7332 u24 24),Z2991,Z2991⟩,(R Z4228 u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4560 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1353,(R (R Z5291 u79 79) u103 103),Z1353,Z1353⟩,⟨(R u45 Z2299 45),(R Z6355 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u56 Z3281 56) 64),(R (R Z7712 u44 44) u108 108),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨Z309,(R (R Z4781 u72 72) u79 79),Z309,Z309⟩,⟨(R u93 Z1490 93),Z5442,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2521 113),(R (R Z6724 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3594⟩,⟨⟨Z750,(R (R Z4896 u72 72) u112 112),Z750,Z750⟩,⟨Z1765,Z5576,Z1765,Z1765⟩,⟨(R u56 Z2795 56),Z7042,(R u56 Z2795 56),(R u56 Z2795 56)⟩,(R Z4016 u72 72)⟩,⟨⟨Z1132,(R (R Z5173 u78 78) u112 112),Z1132,Z1132⟩,⟨Z1984,(R Z5821 u103 103),Z1984,Z1984⟩,⟨Z3031,(R Z7501 u24 24),Z3031,Z3031⟩,(R Z4260 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z4632 u103 103) u112 112),Z88,Z88⟩,⟨Z1381,(R Z5325 u84 84),Z1381,Z1381⟩,⟨(R u109 Z2322 109),Z6428,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3393⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4812 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1510 29),(R (R Z5483 u103 103) u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2579 49),Z6813,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3710⟩,⟨⟨(R Z932 u84 84),(R (R Z5071 u78 78) u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1828,(R Z5633 u112 112),Z1828,Z1828⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7103,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩,(R (R Z4123 u78 78) u79 79)⟩,⟨⟨(R Z1172 u24 24),(R (R Z5198 u79 79) u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u56 Z2040 56),(R Z5855 u112 112),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z3051,(R (R Z7548 u44 44) u108 108),Z3051,Z3051⟩,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4700 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1411,(R (R Z5385 u84 84) u112 112),Z1411,Z1411⟩,⟨(R u109 Z2360 109),Z6512,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3467⟩,⟨⟨(R Z510 u78 78),(R Z4836 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5507,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2628,Z6857,Z2628,Z2628⟩,Z3794⟩,⟨⟨Z991,(R Z5103 u78 78),Z991,Z991⟩,⟨(R Z1870 u108 108),Z5695,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2965,Z7204,Z2965,Z2965⟩,(R Z4179 u78 78)⟩,⟨⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5223 u79 79),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2116 109),Z6030,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7584,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R Z4402 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4459,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1328,(R Z5256 u79 79),Z1328,Z1328⟩,⟨Z2215,(R (R Z6142 u44 44) u108 108),Z2215,Z2215⟩,⟨(R Z3258 u128 128),(R Z7643 u24 24),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z262,(R (R Z4762 u72 72) u78 78),Z262,Z262⟩,⟨(R u29 Z1470 29),(R Z5417 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2508 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3564⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4881 u72 72) u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1734,(R Z5559 u103 103),Z1734,Z1734⟩,⟨Z2770,(R Z6971 u24 24),Z2770,Z2770⟩,(R (R Z3978 u72 72) u78 78)⟩,⟨⟨Z1095,(R Z5155 u78 78),Z1095,Z1095⟩,⟨Z1966,Z5799,Z1966,Z1966⟩,⟨Z2996,(R (R (R Z7336 u24 24) u44 44) u108 108),Z2996,Z2996⟩,(R (R Z4236 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4591 u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1357,(R Z5301 u79 79),Z1357,Z1357⟩,⟨(R u45 Z2304 45),Z6366,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3325,Z7719,Z3325,Z3325⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4792 u72 72) u84 84),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1494 93),Z5452,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2532 49),Z6740,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4903 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1799,Z5584,Z1799,Z1799⟩,⟨Z2828,(R (R Z7061 u44 44) u108 108),Z2828,Z2828⟩,(R Z4024 u72 72)⟩,⟨⟨Z1137,(R (R Z5178 u78 78) u112 112),Z1137,Z1137⟩,⟨Z1999,(R Z5827 u103 103),Z1999,Z1999⟩,⟨Z3035,(R (R Z7515 u44 44) u108 108),Z3035,Z3035⟩,(R (R Z4294 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4643 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1388,(R (R Z5335 u84 84) u112 112),Z1388,Z1388⟩,⟨(R u109 Z2326 109),(R Z6460 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3427⟩,⟨⟨(R u65 Z440 65),(R (R Z4818 u72 72) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1531 93),(R Z5489 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2590 49),(R Z6823 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3724⟩,⟨⟨Z945,(R (R (R Z5083 u78 78) u84 84) u112 112),Z945,Z945⟩,⟨Z1845,(R Z5645 u112 112),Z1845,Z1845⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z7112 u24 24),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩,(R Z4134 u78 78)⟩,⟨⟨Z1178,(R (R (R Z5203 u79 79) u84 84) u112 112),Z1178,Z1178⟩,⟨(R u56 Z2046 56),(R Z5867 u112 112),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3061,Z7558,Z3061,Z3061⟩,Z4359⟩⟩,⟨⟨⟨Z147,(R Z4708 u112 112),Z147,Z147⟩,⟨Z1422,(R (R Z5391 u84 84) u103 103),Z1422,Z1422⟩,⟨Z2382,(R (R Z6542 u44 44) u108 108),Z2382,Z2382⟩,Z3505⟩,⟨⟨(R Z533 u12 12),(R (R Z4844 u72 72) u112 112),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5516 u112 112),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2668,Z6887,Z2668,Z2668⟩,Z3829⟩,⟨⟨Z998,(R Z5112 u78 78),Z998,Z998⟩,⟨(R u109 Z1905 109),Z5705,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2975,(R Z7227 u24 24),Z2975,Z2975⟩,(R Z4184 u78 78)⟩,⟨⟨(R u29 Z1267 29),(R Z5229 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2145,Z6060,Z2145,Z2145⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7605 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4467,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1335,(R Z5279 u79 79),Z1335,Z1335⟩,⟨Z2235,Z6162,Z2235,Z2235⟩,⟨Z3263,(R (R (R Z7660 u24 24) u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨Z292,(R (R Z4767 u72 72) u78 78),Z292,Z292⟩,⟨(R u29 Z1477 29),Z5429,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2512 113),Z6656,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3572⟩,⟨⟨(R Z693 u16 16),(R Z4886 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1750,(R Z5564 u103 103),Z1750,Z1750⟩,⟨Z2780,Z6984,Z2780,Z2780⟩,(R (R Z3984 u72 72) u79 79)⟩,⟨⟨(R Z1117 u24 24),(R Z5162 u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1971,Z5806,Z1971,Z1971⟩,⟨Z3006,Z7365,Z3006,Z3006⟩,(R Z4247 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4611,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1363,(R (R Z5306 u79 79) u112 112),Z1363,Z1363⟩,⟨(R u109 Z2314 109),Z6378,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3335,Z7742,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4797 u72 72) u84 84),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1498 93),Z5472,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2552 113),Z6795,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3649⟩,⟨⟨Z883,(R (R Z5060 u78 78) u79 79),Z883,Z883⟩,⟨Z1815,(R Z5593 u112 112),Z1815,Z1815⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7088 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4038 u72 72)⟩,⟨⟨Z1145,(R (R Z5184 u78 78) u112 112),Z1145,Z1145⟩,⟨Z2032,(R Z5835 u103 103),Z2032,Z2032⟩,⟨Z3043,Z7520,Z3043,Z3043⟩,(R Z4308 u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4663,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1401,(R Z5350 u84 84),Z1401,Z1401⟩,⟨(R u45 Z2331 45),(R Z6472 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3455⟩,⟨⟨Z459,(R Z4823 u72 72),Z459,Z459⟩,⟨(R u29 Z1564 29),(R Z5494 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2604 113),Z6833,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3741⟩,⟨⟨Z962,(R Z5089 u78 78),Z962,Z962⟩,⟨Z1856,(R Z5667 u112 112),Z1856,Z1856⟩,⟨(R u113 Z2928 113),Z7124,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4159 u78 78) u103 103)⟩,⟨⟨Z1182,(R Z5209 u79 79),Z1182,Z1182⟩,⟨(R u56 Z2050 56),Z5958,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3080,(R (R (R Z7571 u24 24) u44 44) u108 108),Z3080,Z3080⟩,Z4363⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4728,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u96 Z1440 96),(R (R Z5396 u84 84) u103 103),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2386 45),Z6556,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3521⟩,⟨⟨(R u76 Z547 76),(R (R Z4860 u72 72) u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5524 u103 103),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u113 Z2708 113),Z6906,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3856⟩,⟨⟨Z1005,(R Z5118 u78 78),Z1005,Z1005⟩,⟨Z1934,(R (R Z5763 u103 103) u112 112),Z1934,Z1934⟩,⟨Z2983,Z7309,Z2983,Z2983⟩,(R Z4194 u79 79)⟩,⟨⟨(R u93 Z1292 93),(R Z5234 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2161,Z6084,Z2161,Z2161⟩,⟨Z3201,(R (R Z7614 u44 44) u108 108),Z3201,Z3201⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4502,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1343,(R (R Z5286 u79 79) u103 103),Z1343,Z1343⟩,⟨(R Z2239 u108 108),Z6242,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 Z3270 64),(R Z7674 u24 24),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R (R Z4776 u72 72) u79 79) u103 103),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1486 93),(R Z5435 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2516 113),Z6676,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3582⟩,⟨⟨(R Z745 u16 16),(R Z4891 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1759,Z5571,Z1759,Z1759⟩,⟨(R Z2784 u120 120),Z6990,(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R Z3996 u72 72)⟩,⟨⟨Z1122,(R (R (R Z5167 u78 78) u103 103) u112 112),Z1122,Z1122⟩,⟨Z1975,Z5814,Z1975,Z1975⟩,⟨Z3026,Z7490,Z3026,Z3026⟩,(R Z4252 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1370,(R Z5318 u84 84),Z1370,Z1370⟩,⟨(R u109 Z2318 109),Z6408,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3351,(R (R Z7798 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z360,(R Z4807 u72 72),Z360,Z360⟩,⟨(R u29 Z1506 29),Z5478,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2556 113),(R Z6806 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3675⟩,⟨⟨Z927,(R (R Z5066 u78 78) u79 79),Z927,Z927⟩,⟨Z1821,Z5622,Z1821,Z1821⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7099,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩,(R Z4044 u72 72)⟩,⟨⟨Z1167,(R Z5191 u78 78),Z1167,Z1167⟩,⟨(R u56 Z2036 56),(R Z5845 u112 112),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3047,Z7536,Z3047,Z3047⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4683,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1407,(R (R Z5374 u84 84) u103 103),Z1407,Z1407⟩,⟨(R u45 Z2335 45),Z6503,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3462⟩,⟨⟨(R u76 Z489 76),(R (R Z4830 u72 72) u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1568 29),(R Z5500 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2614 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3761⟩,⟨⟨(R Z984 u84 84),(R Z5099 u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1865 u108 108),(R (R Z5682 u103 103) u112 112),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2942,Z7146,Z2942,Z2942⟩,(R Z4167 u78 78)⟩,⟨⟨Z1196,(R Z5219 u79 79),Z1196,Z1196⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),Z5998,(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7580,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4368⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z4751 u72 72) u78 78) u79 79),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u96 Z1446 96),(R (R Z5403 u84 84) u112 112),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u45 Z2398 45),Z6594,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3530⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4871 u72 72) u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5531,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2734,Z6948,Z2734,Z2734⟩,Z3873⟩,⟨⟨(R u29 Z1044 29),(R Z5125 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1945,(R Z5782 u112 112),Z1945,Z1945⟩,⟨Z2987,Z7318,Z2987,Z2987⟩,(R Z4204 u79 79)⟩,⟨⟨Z1309,(R Z5241 u79 79),Z1309,Z1309⟩,⟨(R Z2185 u108 108),Z6114,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3207 u128 128),(R Z7633 u24 24),(R Z3207 u128 128),(R Z3207 u128 128)⟩,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4450 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1322,(R Z5249 u79 79),Z1322,Z1322⟩,⟨(R Z2210 u44 44),Z6137,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3237,(R Z7639 u24 24),Z3237,Z3237⟩⟩,⟨⟨Z249,(R (R Z4756 u72 72) u78 78),Z249,Z249⟩,⟨(R u96 (R u76 Z1458 76) 96),(R (R Z5411 u84 84) u112 112),(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,⟨(R u49 Z2505 49),(R (R Z6634 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3540⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4877 u72 72) u103 103),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5556,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2752,(R Z6959 u24 24),Z2752,Z2752⟩,Z3880⟩,⟨⟨(R u93 Z1077 93),(R Z5136 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1962,(R Z5793 u103 103),Z1962,Z1962⟩,⟨Z2993,(R Z7333 u24 24),Z2993,Z2993⟩,(R Z4231 u79 79)⟩⟩,⟨⟨⟨Z35,Z4580,Z35,Z35⟩,⟨Z1354,(R (R Z5293 u79 79) u112 112),Z1354,Z1354⟩,⟨(R u45 Z2300 45),(R Z6356 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3319,(R (R Z7713 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z310,(R (R Z4782 u72 72) u79 79),Z310,Z310⟩,⟨(R u93 Z1491 93),Z5447,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2525 49),Z6734,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4897 u72 72) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,(R Z5578 u112 112),Z1770,Z1770⟩,⟨(R u56 Z2796 56),Z7055,(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R (R Z4018 u72 72) u103 103)⟩,⟨⟨Z1133,(R Z5175 u78 78),Z1133,Z1133⟩,⟨Z1987,(R (R Z5823 u103 103) u112 112),Z1987,Z1987⟩,⟨Z3032,(R (R (R Z7505 u24 24) u44 44) u108 108),Z3032,Z3032⟩,(R Z4278 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4639 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1382,(R Z5326 u84 84),Z1382,Z1382⟩,⟨(R u109 Z2323 109),Z6432,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3395⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4813 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5485 u103 103),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u49 Z2587 49),(R Z6818 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3715⟩,⟨⟨(R Z933 u84 84),(R (R Z5072 u78 78) u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1830,Z5636,Z1830,Z1830⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z7107 u24 24),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩,(R (R Z4124 u78 78) u79 79)⟩,⟨⟨(R Z1173 u24 24),(R (R Z5199 u79 79) u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u56 Z2042 56),(R Z5856 u112 112),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3052,(R (R Z7549 u44 44) u108 108),Z3052,Z3052⟩,(R Z4351 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4702 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1413,(R Z5387 u84 84),Z1413,Z1413⟩,⟨(R u109 Z2361 109),Z6516,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3493⟩,⟨⟨Z512,(R Z4837 u72 72),Z512,Z512⟩,⟨(R u93 Z1590 93),Z5508,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u56 Z2646 56),(R (R Z6864 u44 44) u108 108),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3800⟩,⟨⟨Z992,(R Z5108 u78 78),Z992,Z992⟩,⟨Z1871,(R Z5699 u112 112),Z1871,Z1871⟩,⟨Z2969,Z7206,Z2969,Z2969⟩,(R Z4180 u78 78)⟩,⟨⟨Z1254,(R Z5226 u79 79),Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z6046,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7585,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4403 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4462,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1329,(R Z5275 u79 79),Z1329,Z1329⟩,⟨Z2229,Z6146,Z2229,Z2229⟩,⟨(R Z3259 u128 128),(R Z7650 u24 24),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z263,(R (R (R Z4763 u72 72) u78 78) u112 112),Z263,Z263⟩,⟨(R u29 Z1472 29),Z5418,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2509 113),(R (R Z6642 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3566⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4882 u72 72) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1735,(R Z5560 u103 103),Z1735,Z1735⟩,⟨Z2777,(R Z6974 u24 24),Z2777,Z2777⟩,(R (R Z3979 u72 72) u78 78)⟩,⟨⟨Z1101,(R Z5158 u78 78),Z1101,Z1101⟩,⟨Z1967,Z5801,Z1967,Z1967⟩,⟨Z2997,(R Z7341 u24 24),Z2997,Z2997⟩,(R Z4243 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4592 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1359,(R Z5302 u79 79),Z1359,Z1359⟩,⟨(R u45 Z2306 45),Z6368,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3327,Z7733,Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4793 u72 72) u84 84),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1495 93),Z5453,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2549 113),Z6742,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5057 u78 78) u79 79) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1800,Z5585,Z1800,Z1800⟩,⟨Z2831,Z7082,Z2831,Z2831⟩,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨Z1140,(R Z5180 u78 78),Z1140,Z1140⟩,⟨Z2001,(R (R Z5829 u103 103) u112 112),Z2001,Z2001⟩,⟨Z3037,Z7516,Z3037,Z3037⟩,(R (R Z4295 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4644 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1394,(R Z5337 u84 84),Z1394,Z1394⟩,⟨(R u109 Z2328 109),(R Z6462 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3451⟩,⟨⟨(R u65 Z446 65),(R Z4819 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1533 93),Z5491,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2591 49),(R Z6825 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3733⟩,⟨⟨Z953,(R (R Z5085 u78 78) u84 84),Z953,Z953⟩,⟨Z1850,(R Z5646 u112 112),Z1850,Z1850⟩,⟨(R u56 (R Z2863 u24 24) 56),Z7120,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩,(R Z4138 u78 78)⟩,⟨⟨Z1179,(R (R Z5205 u79 79) u84 84),Z1179,Z1179⟩,⟨(R u56 Z2047 56),(R Z5868 u112 112),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u64 Z3065 64),(R Z7567 u24 24),(R u64 Z3065 64),(R u64 Z3065 64)⟩,Z4360⟩⟩,⟨⟨⟨Z148,Z4723,Z148,Z148⟩,⟨Z1428,(R (R (R Z5392 u84 84) u103 103) u112 112),Z1428,Z1428⟩,⟨(R u45 Z2383 45),(R (R Z6544 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3506⟩,⟨⟨(R u76 Z541 76),(R Z4846 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5518,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R Z2675 u120 120),(R Z6889 u24 24),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3830⟩,⟨⟨Z999,(R Z5113 u78 78),Z999,Z999⟩,⟨(R u109 Z1906 109),Z5706,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2976,(R (R Z7241 u44 44) u108 108),Z2976,Z2976⟩,(R Z4187 u78 78)⟩,⟨⟨(R u93 Z1281 93),(R (R Z5230 u79 79) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,Z6070,Z2156,Z2156⟩,⟨Z3158,Z7606,Z3158,Z3158⟩,Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4483 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1337,(R (R Z5280 u79 79) u112 112),Z1337,Z1337⟩,⟨(R Z2236 u108 108),Z6190,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 (R u56 Z3266 56) 64),(R Z7661 u24 24),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4771 u72 72) u79 79),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1483 29),Z5430,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2513 113),Z6660,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3575⟩,⟨⟨(R Z694 u16 16),(R Z4887 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1751,(R Z5565 u103 103),Z1751,Z1751⟩,⟨(R Z2781 u120 120),(R (R Z6985 u44 44) u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R (R Z3986 u72 72) u84 84)⟩,⟨⟨(R Z1118 u24 24),(R Z5163 u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1972,(R Z5808 u112 112),Z1972,Z1972⟩,⟨Z3009,Z7366,Z3009,Z3009⟩,(R Z4248 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1367,(R Z5310 u79 79),Z1367,Z1367⟩,⟨(R u109 Z2315 109),Z6386,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3337,(R (R Z7769 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4800 u72 72),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1499 93),Z5474,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2553 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3651⟩,⟨⟨Z894,(R (R Z5061 u78 78) u79 79),Z894,Z894⟩,⟨(R Z1817 u103 103),Z5596,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7089,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R Z4040 u72 72)⟩,⟨⟨Z1146,(R (R Z5185 u78 78) u112 112),Z1146,Z1146⟩,⟨(R u56 Z2033 56),(R Z5836 u103 103),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3044,(R (R Z7524 u44 44) u108 108),Z3044,Z3044⟩,(R Z4310 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4668,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1403,(R (R Z5358 u84 84) u112 112),Z1403,Z1403⟩,⟨(R u45 Z2332 45),(R Z6476 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3456⟩,⟨⟨Z465,(R Z4824 u72 72),Z465,Z465⟩,⟨(R u29 Z1565 29),Z5496,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2605 113),Z6834,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3756⟩,⟨⟨Z979,(R Z5090 u78 78),Z979,Z979⟩,⟨Z1857,Z5670,Z1857,Z1857⟩,⟨(R u113 Z2933 113),Z7125,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4160 u78 78) u103 103)⟩,⟨⟨Z1184,(R Z5213 u79 79),Z1184,Z1184⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z5974,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z3087,(R Z7572 u24 24),Z3087,Z3087⟩,Z4364⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4730,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u76 Z1442 76),(R (R Z5398 u84 84) u112 112),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2393 45),(R (R Z6574 u44 44) u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3524⟩,⟨⟨(R u76 Z548 76),(R Z4866 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5525,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u113 Z2714 113),Z6909,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3861⟩,⟨⟨Z1009,(R (R Z5119 u78 78) u103 103),Z1009,Z1009⟩,⟨Z1936,Z5777,Z1936,Z1936⟩,⟨Z2984,Z7310,Z2984,Z2984⟩,(R Z4198 u79 79)⟩,⟨⟨(R u93 Z1293 93),(R Z5238 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2170,Z6088,Z2170,Z2170⟩,⟨Z3202,(R (R Z7615 u44 44) u108 108),Z3202,Z3202⟩,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4503,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1347,(R (R (R Z5287 u79 79) u103 103) u112 112),Z1347,Z1347⟩,⟨(R Z2240 u108 108),(R Z6246 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R (R Z7690 u44 44) u108 108),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨Z300,(R (R Z4777 u72 72) u79 79),Z300,Z300⟩,⟨(R u93 Z1487 93),(R Z5438 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2517 113),Z6680,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3589⟩,⟨⟨(R Z746 u16 16),(R Z4892 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1761,(R Z5572 u112 112),Z1761,Z1761⟩,⟨Z2785,(R (R Z7009 u44 44) u108 108),Z2785,Z2785⟩,(R Z3998 u72 72)⟩,⟨⟨Z1124,(R (R Z5169 u78 78) u103 103),Z1124,Z1124⟩,⟨Z1976,Z5815,Z1976,Z1976⟩,⟨Z3028,(R (R Z7494 u44 44) u108 108),Z3028,Z3028⟩,(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4623 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1374,(R (R Z5319 u84 84) u103 103),Z1374,Z1374⟩,⟨(R u109 Z2319 109),Z6418,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3352,(R (R Z7799 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z366,(R (R Z4808 u72 72) u112 112),Z366,Z366⟩,⟨(R u29 Z1507 29),Z5480,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2557 113),Z6807,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3680⟩,⟨⟨Z928,(R (R Z5067 u78 78) u79 79),Z928,Z928⟩,⟨Z1822,(R Z5626 u103 103),Z1822,Z1822⟩,⟨(R u56 Z2843 56),(R (R Z7100 u44 44) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R Z4047 u72 72)⟩,⟨⟨(R Z1169 u24 24),(R Z5192 u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2037,(R Z5846 u112 112),Z2037,Z2037⟩,⟨Z3048,(R (R Z7539 u44 44) u108 108),Z3048,Z3048⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4687,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1408,(R Z5380 u84 84),Z1408,Z1408⟩,⟨(R u45 Z2336 45),(R (R Z6506 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3463⟩,⟨⟨(R u76 Z499 76),(R Z4832 u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1569 29),(R Z5501 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2615 113),Z6848,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3763⟩,⟨⟨(R Z985 u84 84),(R Z5100 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1866 u108 108),(R Z5684 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2946,Z7148,Z2946,Z2946⟩,(R (R Z4170 u78 78) u112 112)⟩,⟨⟨Z1198,(R Z5220 u79 79),Z1198,Z1198⟩,⟨(R u45 Z2084 45),(R (R Z6002 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7581 u44 44) u108 108),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,Z4370⟩⟩,⟨⟨⟨Z218,(R (R (R Z4752 u72 72) u78 78) u84 84),Z218,Z218⟩,⟨(R u76 Z1449 76),(R Z5406 u84 84),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2420 109),(R (R Z6604 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3531⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4873 u72 72),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5549,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u56 Z2736 56),Z6950,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3874⟩,⟨⟨(R u29 Z1056 29),(R Z5126 u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1946,Z5786,Z1946,Z1946⟩,⟨Z2988,(R Z7320 u24 24),Z2988,Z2988⟩,(R Z4206 u79 79)⟩,⟨⟨Z1310,(R (R Z5242 u79 79) u112 112),Z1310,Z1310⟩,⟨(R Z2186 u108 108),Z6118,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3208 u128 128),(R Z7635 u24 24),(R Z3208 u128 128),(R Z3208 u128 128)⟩,(R Z4439 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22527 ok22527)
