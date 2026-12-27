import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s36299 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249067233) (lf 127555160834096) (lf 57349)) (node (lf 8191210140077751713934) (lf 7084261376612771282968) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 9371765743541136310324) (lf 4362592311) (lf 4362592311)) (node (lf 8657838161) (lf 1130511270421233712) (lf 8657838161) (lf 8657838161))) (node (node (lf 5033517067) (lf 3359023) (lf 9076590807967389319204) (lf 5033517067)) (node (lf 90673421238059478307651620) (lf 6420241642551826022428) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 126457260597382) (lf 116561118134336) (lf 126457260597382) (lf 126457260597382)) (node (lf 15503777959) (lf 6051198665889813790732) (lf 15503777959) (lf 15503777959))) (node (node (lf 1225005488064806924) (lf 3195245) (lf 9076734929752535203888) (lf 1225005488064806924)) (node (lf 16174817457) (lf 7527082316872943042590) (lf 16174817457) (lf 16174817457)) (node (lf 53331750363153) (lf 1130494775330652172) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452463) (lf 91268994875406) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84023517546404981246148614) (lf 7527046280379342618640) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 109962706092076) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 1130534358420930582) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1675403389523623988) (lf 96767089967126) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 127556503011396) (lf 4630683653)) (node (lf 1368103) (lf 95667712540696) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 139650057355316) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 1130517868027969592) (lf 1892581) (lf 1892581))) (node (node (lf 86321394720907) (lf 3350935) (lf 9002902910864219226148) (lf 86321394720907)) (node (lf 26941189316623) (lf 7896017197248293535772) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035271) (lf 123158724870216) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145189) (lf 130851279847436) (lf 16175145189) (lf 16175145189))) (node (node (lf 1543675923) (lf 3187075) (lf 9076689898154307928120) (lf 1543675923)) (node (lf 31339638579221) (lf 112160789856286) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080987069898653896) (lf 1153006726154289164) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856716849) (lf 9002749776382260445198) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782145159) (lf 7084360451406527102992) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416639129) (lf 123156845821996) (lf 12416639129) (lf 12416639129)) (node (lf 1549291054011318296) (lf 13959913552) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 17114783959) (lf 8560027923010472411158) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 2617434119) (lf 3277077) (lf 134154378182736) (lf 2617434119)) (node (lf 15637733541) (lf 7896071238244798824472) (lf 15637733541) (lf 15637733541)) (node (lf 1153027620231151800) (lf 116560447045686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 1130538759554515012) (lf 7852564517) (lf 7852564517))) (node (node (lf 6346382602072256233604) (lf 3293511) (lf 7231952430489609371686) (lf 6346382602072256233604)) (node (lf 8781505959783715651726) (lf 112160655638556) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162573) (lf 131955086458956) (lf 59928820162573) (lf 59928820162573)) (node (lf 59930564993069) (lf 7674638245168773726220) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 83418980840614172431630340) (lf 7084234350616960499728) (lf 9445669822222513602628) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 7379481350381815316524) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 1044920335231418382) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 9445777878926756741134) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101165338640532) (lf 7527172381168909221904) (lf 101165338640532) (lf 101165338640532)) (node (lf 94905178124558540946620442) (lf 7822284274044454305838) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 1130494776941264932) (lf 1728667) (lf 1728667)) (node (lf 16577798329) (lf 8560181045397803286550) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1253511) (lf 3227941) (lf 6494001601647080685604) (lf 1253511)) (node (lf 10994736874783114616842) (lf 117657945423896) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 117111747289221) (lf 109964048269376) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 1130537662458789992) (lf 7047274567) (lf 7047274567))) (node (node (lf 87420906365063) (lf 3375457) (lf 7305793455477668479024) (lf 87420906365063)) (node (lf 106114751783085) (lf 139648446742556) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886822541) (lf 131955623329876) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218402152620) (lf 8781695091172493295628) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117110136283269) (lf 7822122127965194256400) (lf 9445795924111591833670) (lf 117110136283269)) (node (lf 65424767508503) (lf 7822239236948668891180) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653250196) (lf 1130533258775068692) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445818463007429755056) (lf 6493992585651732906004) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 990878240020267148) (lf 8855391997673941401616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9224227824150015983770) (lf 123156980039726) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 1130504672680280102) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711704186634616894) (lf 134151425392676) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1106053) (lf 17248952545) (lf 135251742343216) (lf 1106053)) (node (lf 1315106070263595045) (lf 8855148807692109463576) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 4228309039) (lf 7527172400960118521908) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942032) (lf 1130517867491098672) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476787339) (lf 3244337) (lf 8560118002699601379364) (lf 11476787339)) (node (lf 130303739125925) (lf 7527046286976412385308) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453701) (lf 117660629778496) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282160193960349040712) (lf 6051207673089068548108) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1225023082331250700) (lf 3285391) (lf 9445777897618454413360) (lf 1225023082331250700)) (node (lf 1466419) (lf 100066161770526) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078722576) (lf 1130512367516958732) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1144046262788374702) (lf 108861181181966) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 87421443301511) (lf 94567664025616) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542169) (lf 8855355984270085161004) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839167561) (lf 11007123492) (lf 5839167561) (lf 5839167561)) (node (lf 16443547829) (lf 114359276273686) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1351813) (lf 3514795) (lf 135253084520516) (lf 1351813)) (node (lf 1324114369164140550) (lf 98966247473176) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 9371810785588483047582) (lf 9371909858729212428340) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990887) (lf 1130537659237564472) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093899) (lf 3506497) (lf 9003056033251550101540) (lf 112710479093899)) (node (lf 61026049777679) (lf 7822239228152575868956) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399365) (lf 7896161336625625464904) (lf 14027399365) (lf 14027399365)) (node (lf 1974505) (lf 6493992581253686394892) (lf 1974505) (lf 1974505))) (node (node (lf 14161191059) (lf 3383707) (lf 9445669815625443835960) (lf 14161191059)) (node (lf 64325255864341) (lf 131951999451166) (lf 64325255864341) (lf 64325255864341)) (node (lf 1080987069898621072) (lf 10403037198) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 70926084186161) (lf 6789194530728616263694) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7896026202252887867526) (lf 9371756716550672252944) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 7379508373079091216430) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608356753915930) (lf 15838961772) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577650871) (lf 9445471638550141501462) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1237127) (lf 3391773) (lf 130857453863016) (lf 1237127)) (node (lf 1908903) (lf 9371810764144247308312) (lf 1908903) (lf 1908903)) (node (lf 1613893) (lf 139650191573046) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1071965573368102982) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980976582788) (lf 3490125) (lf 9445615762534310641702) (lf 7527046286980976582788)) (node (lf 35737416622125) (lf 117658213859356) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114897932) (lf 1736788) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016382146554406048989228) (lf 7674674273965792755724) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626131) (lf 7822104113566684741648) (lf 8781713136357328388164) (lf 99516339626131)) (node (lf 134702859460757) (lf 95669054717996) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 1071941932995690510) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363505) (lf 91269397528596) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1286299) (lf 109960827043856) (lf 1286299) (lf 1286299)) (node (lf 1548443) (lf 9371810776238875213870) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 1130511269615927332) (lf 1810525) (lf 1810525)) (node (lf 140753999134952) (lf 9076734915458884042774) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1187973) (lf 3162407) (lf 8560036937906308562980) (lf 1187973)) (node (lf 11745452171) (lf 116558433779736) (lf 11745452171) (lf 11745452171)) (node (lf 1026937276696404100) (lf 8855355995265201438784) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449927719) (lf 1130537662861443182) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 3514795) (lf 8781532981377116962864) (lf 96217938911367)) (node (lf 11879702673) (lf 7379472335485979164702) (lf 11879702673) (lf 11879702673)) (node (lf 8707800064226900869260) (lf 9372026971011221946454) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080994217999302828) (lf 5534689832924518449166) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7822230218758660702340) (lf 6420178585559972954128) (lf 8781695128555888640080) (lf 7822230218758660702340)) (node (lf 93696104730988573316399126) (lf 7527136367765052981292) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839052823) (lf 1130493676490096662) (lf 5839052823) (lf 5839052823)) (node (lf 16577896691) (lf 9076536755975767752724) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302559) (lf 131951059927056) (lf 1302559) (lf 1302559)) (node (lf 4362575901) (lf 8855392014166615818286) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 936839992360697894) (lf 8523620447) (lf 8523620447)) (node (lf 141304358887647) (lf 101166210285606) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1204359) (lf 1157564758318907584) (lf 114361557975096) (lf 1204359)) (node (lf 11611185285) (lf 7527046284777389129752) (lf 11611185285) (lf 11611185285)) (node (lf 8523341871) (lf 109963242962996) (lf 8523341871) (lf 8523341871)) (node (lf 140752589668560) (lf 1071953478740197424) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 24740957888523) (lf 3178809) (lf 9445561718239270469668) (lf 24740957888523)) (node (lf 6936768500368374268044) (lf 9371720694350722990108) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874311) (lf 9372026958916594040896) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621357445551800392) (lf 8781325796003048243212) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 14026940559) (lf 3195253) (lf 8560172056890246201400) (lf 14026940559)) (node (lf 12148170899) (lf 7527136360068471586846) (lf 12148170899) (lf 12148170899)) (node (lf 114912724066449) (lf 1130531059214909452) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856946281) (lf 135249460641806) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118207768879239) (lf 7379481334988652527632) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639157) (lf 131952938975276) (lf 12416639157) (lf 12416639157)) (node (lf 5839069209) (lf 11812429872) (lf 5839069209) (lf 5839069209)) (node (lf 2023543) (lf 134150485868566) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221601413) (lf 3162383) (lf 129755660517446) (lf 13221601413)) (node (lf 12282290311) (lf 7896026202248525037592) (lf 12282290311) (lf 12282290311)) (node (lf 96718788228421268288241712) (lf 7822284278442500816950) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315726437) (lf 936856485035114564) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787525) (lf 3195205) (lf 9076861023945032040484) (lf 112709673787525)) (node (lf 131403519221927) (lf 7822284264148849655836) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663051) (lf 123158724870216) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 8560027917512914272268) (lf 7449960523) (lf 7449960523))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 9002902928456405270596) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 8855401012569777553438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839151123) (lf 747682759824424974) (lf 5839151123) (lf 5839151123)) (node (lf 62129454063665) (lf 8707691943194918322190) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 31337759301653) (lf 100065222246416) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581241) (lf 7379517380278345973806) (lf 1581241) (lf 1581241)) (node (lf 2056413) (lf 16846274670) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 7305703369191469744150) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 134156257230956) (lf 11208351879)) (node (lf 1908901) (lf 7896107267041817853976) (lf 1908901) (lf 1908901)) (node (lf 11953940565910847266820) (lf 8855401025763917086774) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15906676901) (lf 1130531063778312272) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603766799) (lf 3293521) (lf 9445624769733565399078) (lf 25840603766799)) (node (lf 62126769446959) (lf 7896161312436369653788) (lf 62126769446959) (lf 62126769446959)) (node (lf 130305886871749) (lf 139652339056726) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 7674728317161321299980) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 99516339658901) (lf 9371630615761105649680) (lf 8560226107782356140102) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 98967589650476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 1130493676355878932) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057660081) (lf 108861583835156) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1286173) (lf 112159850332176) (lf 1286173) (lf 1286173)) (node (lf 1564827) (lf 109962840309806) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 1130531060825522212) (lf 6241820749) (lf 6241820749)) (node (lf 140753999036600) (lf 96768029491236) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 1646725) (lf 3309863) (lf 9445480653445977653284) (lf 1646725)) (node (lf 1417261) (lf 131951596797976) (lf 1417261) (lf 1417261)) (node (lf 1468229558448218118) (lf 117660629778496) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16040927463) (lf 78074720927756) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206245908618) (lf 3309923) (lf 8560181059691454447664) (lf 783713206245908618)) (node (lf 132503030849681) (lf 8855211861385427648542) (lf 132503030849681) (lf 132503030849681)) (node (lf 1712209) (lf 139654083887216) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 8707529813608332689422) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 17044108140563) (lf 86871082516496) (lf 9445831958406169002064) (lf 17044108140563)) (node (lf 135802505322647) (lf 8265006130714777223212) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 1130504671606538262) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880243) (lf 7674638249566820237332) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777399822) (lf 6715317487938654404632) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 9371909855430677545006) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 1130533259983028262) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099197104318) (lf 129753513033766) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1409392645) (lf 3219847) (lf 135252279214136) (lf 1409392645)) (node (lf 99517413499013) (lf 6715398552731947221016) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 116560312827956) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 1130538758212337712) (lf 942181) (lf 942181))) (node (node (lf 24740957888517) (lf 3391803) (lf 9076680879959936892964) (lf 24740957888517)) (node (lf 8707709974640019669132) (lf 95667980976156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028805) (lf 112163608428616) (lf 7047028805) (lf 7047028805)) (node (lf 15638257865) (lf 107761535320076) (lf 15638257865) (lf 15638257865))) (node (node (lf 114910844559501) (lf 3252619) (lf 7674737348549831868472) (lf 114910844559501)) (node (lf 16308920467) (lf 7527172388865490616350) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353737) (lf 1130534357749841932) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084202601) (lf 6789140487533087719438) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 118209782145171) (lf 7895990169053459496976) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719513) (lf 116559775957036) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510157849) (lf 13154607172) (lf 6510157849) (lf 6510157849)) (node (lf 17114783987) (lf 6493992586751244533782) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1105927) (lf 3457297) (lf 140750776959046) (lf 1105927)) (node (lf 127005875364007) (lf 7379562404179991855128) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806492703664571351088) (lf 109963377180726) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7852630117) (lf 1130533261996294212) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049477) (lf 3162439) (lf 7305703377987562766374) (lf 95118293049477)) (node (lf 131403384938639) (lf 109961632350236) (lf 131403384938639) (lf 131403384938639)) (node (lf 128656552321162) (lf 131955086458956) (lf 128656552321162) (lf 128656552321162)) (node (lf 16040943819) (lf 9076536751577721241612) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190542357) (lf 6346364587667236257808) (lf 8707800059272789360708) (lf 46731190542357)) (node (lf 101716973740181) (lf 131951999451166) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 1130511268139532302) (lf 16309215443) (lf 16309215443)) (node (lf 111225898279994892218925104) (lf 9445624756539425865742) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10268893333) (lf 7822284257551779889168) (lf 10268893333) (lf 10268893333)) (node (lf 499755) (lf 8855256906177794457646) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 17181139072) (lf 2056415) (lf 2056415)) (node (lf 16577896681) (lf 7305739397988488773654) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13356032135) (lf 3490079) (lf 140753461313646) (lf 13356032135)) (node (lf 1044936280432230564) (lf 8855355973274968883224) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 112713432342661) (lf 139650191573046) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 1130537660848177232) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961448974183116652550) (lf 3293529) (lf 7231952435987167510576) (lf 9961448974183116652550)) (node (lf 62125695672337) (lf 8855401011470265925660) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724033677) (lf 139654083887216) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823917) (lf 8781541968785162420236) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136316053) (lf 6715317483540607893520) (lf 8781695123058330501190) (lf 117110136316053)) (node (lf 1499191) (lf 9371756731943835041836) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 882790749048438804) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445818464107210014896) (lf 134150351650836) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10478164998020038606860) (lf 123154966773776) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056371) (lf 8855355985369596788782) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 1130537657895387172) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 114360215797796) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646745) (lf 3391789) (lf 8560081973902582349860) (lf 1646745)) (node (lf 59926672416805) (lf 7526983236581629083676) (lf 59926672416805) (lf 59926672416805)) (node (lf 118210990497927) (lf 139650862661696) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 8559928838321111941132) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854093) (lf 3260777) (lf 9445624775231123537968) (lf 26939175854093)) (node (lf 106114751766673) (lf 95668115193886) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192781) (lf 16845471756) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 6789077437138304417806) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47832447000599) (lf 6420241635954756255760) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 7527172396562072010796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 1130517865746268182) (lf 135804116066455) (lf 135804116066455)) (node (lf 64329148440629) (lf 8560181044298291658772) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 855771350710796430) (lf 7895909108658213191704) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058205) (lf 139649654702126) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 1130538757541249062) (lf 17114587351) (lf 17114587351)) (node (lf 70927023743041) (lf 101166881374256) (lf 70927023743041) (lf 70927023743041)))))) (node (node (node (node (node (lf 90117) (lf 17249067201) (lf 129754184122416) (lf 90117)) (node (lf 1351717) (lf 7526983234382605828120) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 105565196386356) (lf 4362592303) (lf 4362592303)) (node (lf 12987084341976450695248) (lf 891809493645049904) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 9597722763) (lf 3408175) (lf 9445525689442251440164) (lf 9597722763)) (node (lf 90673421184014633310388236) (lf 6641602571436743295004) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1035945575462789254) (lf 9371900858127027437632) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9076870068535266164902) (lf 6789068428839538032652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225023080250851340) (lf 3244397) (lf 9445669811227397324848) (lf 1225023080250851340)) (node (lf 16174686353) (lf 98966650126366) (lf 16174686353) (lf 16174686353)) (node (lf 62127843385361) (lf 882790748511567884) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144046262788374758) (lf 96766553096206) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 87421443301523) (lf 94567664025616) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 9371846803936382615596) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553853078) (lf 1130537656955863062) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443662549) (lf 101165136543766) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630814725) (lf 3326211) (lf 129755526299716) (lf 4630814725)) (node (lf 1324087980348203014) (lf 7084360455804573614104) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12819226783) (lf 7896161325630509187124) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 1130531062167699512) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 3375425) (lf 9076689887159191650340) (lf 95117487743115)) (node (lf 61026184060967) (lf 98966515908636) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027399367) (lf 131954818023496) (lf 14027399367) (lf 14027399367)) (node (lf 15638241481) (lf 135249326424076) (lf 15638241481) (lf 15638241481))) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 8560226100085774745656) (lf 82814444134824463330082835)) (node (lf 64324987412517) (lf 9371864810638310735902) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008921229187940496) (lf 698139315632504846) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 70926084186217) (lf 9076536752677232869390) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 6715326495144419672198) (lf 7527082309176361648144) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526453) (lf 131952938975276) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 16846028880) (lf 761931) (lf 761931)) (node (lf 17114783927) (lf 8707601875600417259542) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4764917767) (lf 3162391) (lf 135253889826896) (lf 4764917767)) (node (lf 12416589991) (lf 8265006119719660945432) (lf 12416589991) (lf 12416589991)) (node (lf 1153027620231151792) (lf 117659958689846) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6778560549) (lf 1130517868967493702) (lf 6778560549) (lf 6778560549))) (node (node (lf 7526974222789667537028) (lf 3342663) (lf 7305793449980110340134) (lf 7526974222789667537028)) (node (lf 8781505959783715618958) (lf 8855355975473992138780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928551661581) (lf 139651667968076) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 8560081960708442816524) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 86321931657363) (lf 7379382255796850196496) (lf 8707908145663846449220) (lf 86321931657363)) (node (lf 103916265447573) (lf 7527055302971760164908) (lf 103916265447573) (lf 103916265447573)) (node (lf 7852433477) (lf 1130531059349127182) (lf 7852433477) (lf 7852433477)) (node (lf 141303419363561) (lf 82473304375316) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 237595) (lf 109960827043856) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 7896071250339426730030) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 792723704772952100) (lf 2056395) (lf 2056395)) (node (lf 17248985321) (lf 8707754997987748134934) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 13490135175) (lf 3260709) (lf 6789149506826970382372) (lf 13490135175)) (node (lf 11745468587) (lf 131951596797976) (lf 11745468587) (lf 11745468587)) (node (lf 1026937276964864197) (lf 9371846814931498893376) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7047274535) (lf 1130538761970434152) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387271) (lf 3408225) (lf 7674728336952530599984) (lf 96216999387271)) (node (lf 97318524526737) (lf 6420241643651337650206) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306960629901) (lf 9372026969911710318676) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855504637150434525356) (lf 9445777877827245113356) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6641530511650192507012) (lf 85771570872336) (lf 9445804931310846591046) (lf 6641530511650192507012)) (node (lf 65424633258007) (lf 100067101294636) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 1130537656821645332) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 6789140490831622602772) (lf 7986913395) (lf 7986913395))) (node (node (lf 990895282651873428) (lf 116557896908816) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548349) (lf 131953073193006) (lf 1548349) (lf 1548349)) (node (lf 1008927826794610844) (lf 882796796832153638) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 115457138711704186097745982) (lf 135250937036836) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1138821) (lf 17248952513) (lf 140749300564016) (lf 1138821)) (node (lf 1315106069726666756) (lf 86871619387416) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 4228309023) (lf 109963242962996) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 1044931880975925296) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13624270987) (lf 3391797) (lf 8707691955289546227748) (lf 13624270987)) (node (lf 130304007577741) (lf 94568469331996) (lf 130304007577741) (lf 130304007577741)) (node (lf 4899528773) (lf 9371909865326282195008) (lf 4899528773) (lf 4899528773)) (node (lf 1621357445551800420) (lf 6789077436038792790028) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9731956877) (lf 3457393) (lf 8781713125362212110384) (lf 9731956877)) (node (lf 3691421747) (lf 8855256897381701435422) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461164236816) (lf 936833944040112140) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1144046262788341934) (lf 114358739402766) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 100615985504407) (lf 9371720687753653223440) (lf 100615985504407) (lf 100615985504407)) (node (lf 1405154423445291032) (lf 112161729380396) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 5839167513) (lf 16845668388) (lf 5839167513) (lf 5839167513)) (node (lf 16443416757) (lf 127553416003606) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1613957) (lf 3547567) (lf 140750642741316) (lf 1613957)) (node (lf 12282355879) (lf 9371756720948718764056) (lf 12282355879) (lf 12282355879)) (node (lf 1581121) (lf 131953475846196) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1130538758749208632) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835723) (lf 3522881) (lf 9076843009546522525732) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 100066027552796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638012101) (lf 8855392028460266979400) (lf 15638012101) (lf 15638012101)) (node (lf 1908937) (lf 6789140486433576091660) (lf 1908937) (lf 1908937))) (node (node (lf 12013723795) (lf 3408255) (lf 8781695115361749106744) (lf 12013723795)) (node (lf 64324987297813) (lf 1294366) (lf 64324987297813) (lf 64324987297813)) (node (lf 8855446076609772716176) (lf 16845488142) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129722499121) (lf 7231916388498450808846) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7896026205551489900678) (lf 100065222246416) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1515701) (lf 7896017207143898185774) (lf 1515701) (lf 1515701)) (node (lf 1827037) (lf 15838699628) (lf 1827037) (lf 1827037)) (node (lf 140204310421719) (lf 6494001593950499291158) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1368199) (lf 3440925) (lf 135255500439656) (lf 1368199)) (node (lf 1450149) (lf 7527172385566955733016) (lf 1450149) (lf 1450149)) (node (lf 46734412161093) (lf 8855392018564662329398) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 1130534361642156102) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3539277) (lf 8560181054193896308774) (lf 1171471)) (node (lf 26941189365777) (lf 131951865233436) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912724082885) (lf 139652204838996) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429734148749316948012) (lf 8707691942095406694412) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 117108525670547) (lf 7895891089861657165840) (lf 9445795923012080205892) (lf 117108525670547)) (node (lf 134702322458773) (lf 6715425585324827770924) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 1130534357884059662) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507191877809) (lf 96766955749396) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302683) (lf 9371846788543219826704) (lf 1302683) (lf 1302683)) (node (lf 2056381) (lf 7527172397661583638574) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 891802896575283236) (lf 6510321749) (lf 6510321749)) (node (lf 1153056760913526968) (lf 9445669796933746163734) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 13490069637) (lf 3211559) (lf 8707610890496253411364) (lf 13490069637)) (node (lf 15772016811) (lf 8855401009271242670104) (lf 15772016811) (lf 15772016811)) (node (lf 1026937276964839556) (lf 112163071557696) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7986798663) (lf 1130538762373087342) (lf 7986798663) (lf 7986798663))) (node (node (lf 6420178585566483398790) (lf 3539297) (lf 9076680886557006659632) (lf 6420178585566483398790)) (node (lf 16174686383) (lf 7527046288075924013086) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898132620) (lf 139652339056726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 6051198666989325418510) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 7084261372214724771856) (lf 8781713142954398154832) (lf 7822230220957683957892)) (node (lf 100617327796375) (lf 105564659515436) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986667543) (lf 747682760361295894) (lf 7986667543) (lf 7986667543)) (node (lf 16443662547) (lf 6789194534027151147028) (lf 16443662547) (lf 16443662547))) (node (node (lf 10551816850382935736334) (lf 139647641436176) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074925) (lf 116559910174766) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 1130517866820010022) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099734106334) (lf 108862791794726) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1204363) (lf 3162371) (lf 127555697705016) (lf 1204363)) (node (lf 15369347237) (lf 94568200896536) (lf 15369347237) (lf 15369347237)) (node (lf 8523341855) (lf 9371846808334429126708) (lf 8523341855) (lf 8523341855)) (node (lf 140752589652176) (lf 1130534360165761072) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 24740957921293) (lf 3211577) (lf 7305793448880598712356) (lf 24740957921293)) (node (lf 8707709976289488486564) (lf 7084333436405832597532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028807) (lf 139650862661696) (lf 7047028807) (lf 7047028807)) (node (lf 1621357445551784008) (lf 90169349013516) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 114910844559503) (lf 3277173) (lf 8707746009480191049784) (lf 114910844559503)) (node (lf 16308936883) (lf 105563719991326) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353741) (lf 1062934733606715404) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084202605) (lf 140747018862606) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 118209782161559) (lf 7527055287578597376016) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974297) (lf 1409068) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510256201) (lf 11812167728) (lf 6510256201) (lf 6510256201)) (node (lf 69826975260727) (lf 135249997512726) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 11074183301) (lf 3211535) (lf 130855172161606) (lf 11074183301)) (node (lf 15503646887) (lf 8855256894083166552088) (lf 15503646887) (lf 15503646887)) (node (lf 11806492703664705601592) (lf 105565330604086) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852597349) (lf 1130517868833275972) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293082253) (lf 3227973) (lf 9445795905419894161444) (lf 95118293082253)) (node (lf 131403519221903) (lf 8855301932278463594524) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 131954818023496) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 8707601870102859120652) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 3539327) (lf 9076689904751377694788) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 117658348077086) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430150867) (lf 1130494775464869902) (lf 14430150867) (lf 14430150867)) (node (lf 70926083956785) (lf 8781478919489890746382) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1677910037) (lf 7379562399781945344016) (lf 1677910037) (lf 1677910037)) (node (lf 12953526425) (lf 100067235512366) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 16846323828) (lf 1810587) (lf 1810587)) (node (lf 140204310192311) (lf 7674638250666331865110) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 135255768875116) (lf 13355835527)) (node (lf 1515697) (lf 109961363914776) (lf 1515697) (lf 1515697)) (node (lf 11953940565911115702276) (lf 123157516910646) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443547845) (lf 1130533262801600592) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603750411) (lf 3178841) (lf 8560226090190170095654) (lf 25840603750411)) (node (lf 62125695688721) (lf 8855392004271011168284) (lf 62125695688721) (lf 62125695688721)) (node (lf 130305886871693) (lf 131956428636256) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 8560172032700990390284) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117108525703317) (lf 5829873768000938803216) (lf 9076734941847163109446) (lf 117108525703317)) (node (lf 9002839869819446395028) (lf 7822230229749414133804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 1130494775867523092) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419314385) (lf 114359142055956) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10478020865789331144716) (lf 9371864802941729341456) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056383) (lf 9371846805035894243374) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 1062939682415673380) (lf 6241820701) (lf 6241820701)) (node (lf 140753864818872) (lf 101166076067876) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 1253521) (lf 3326247) (lf 6789194542823244169252) (lf 1253521)) (node (lf 26941055131685) (lf 9372026936926361485336) (lf 26941055131685) (lf 26941055131685)) (node (lf 12027736550504451858438) (lf 123158187999296) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16577798375) (lf 7231763265011608305676) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206245908614) (lf 3342691) (lf 8707755012281399296048) (lf 783713206245908614)) (node (lf 12953460909) (lf 94568603549726) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395977) (lf 698136016963354636) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143666995246) (lf 8781316789903305113614) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 17044108140551) (lf 8855148803294062952464) (lf 8781713156148537688168) (lf 17044108140551)) (node (lf 135801968320663) (lf 8855301941074556616748) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 1130511268676403222) (lf 135804116164759) (lf 135804116164759)) (node (lf 16309182643) (lf 7674674278363839266836) (lf 16309182643) (lf 16309182643))) (node (node (lf 86441664369572064459407374) (lf 7379400274593406222360) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 123156980039726) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 1071947981182058534) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 130853024677926) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 2483134469) (lf 3227907) (lf 140749837434936) (lf 2483134469)) (node (lf 125906229502117) (lf 7379481339386699038744) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 117659824472116) (lf 17114341567) (lf 17114341567)) (node (lf 942183) (lf 1130511270958104632) (lf 942183) (lf 942183))) (node (node (lf 42333143932933) (lf 3473723) (lf 9445615761434799013924) (lf 42333143932933)) (node (lf 8707709976289488437388) (lf 7379508363183486566428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047094345) (lf 9371864833728054919240) (lf 7047094345) (lf 7047094345)) (node (lf 1908967) (lf 114358605185036) (lf 1908967) (lf 1908967))) (node (node (lf 14027202705) (lf 3277175) (lf 8560181064089500958776) (lf 14027202705)) (node (lf 1089971177462849682) (lf 109961766567966) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123709085524113) (lf 1098963530625744908) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856913489) (lf 7231862345302922264590) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488007) (lf 8855220860888101011472) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526455) (lf 9371900847131911159852) (lf 12953526455) (lf 12953526455)) (node (lf 1549291054145634376) (lf 16845930564) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 16577880279) (lf 6789140491931134230550) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1543626759) (lf 3490065) (lf 127557308317776) (lf 1543626759)) (node (lf 1035927981531652230) (lf 7527136356769936703512) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 141300197728433) (lf 112162400469046) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693637) (lf 1071964473856475204) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093893) (lf 3211591) (lf 7674638259462424887334) (lf 112710479093893)) (node (lf 7010555477762724118670) (lf 7822320292945868685340) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 1671244) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 9445471633052583362572) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801155093) (lf 6420151563962208682000) (lf 8781587035567761784900) (lf 46732801155093)) (node (lf 99517816152213) (lf 9372026940224896368670) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 1130512367651176462) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 8560226076996030562318) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715094462613) (lf 8855301925681393827856) (lf 101715094462613) (lf 101715094462613)) (node (lf 516147) (lf 100067235512366) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 17180917883) (lf 1826971) (lf 1826971)) (node (lf 16577896633) (lf 9076626829067826954262) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 10268844167) (lf 3522847) (lf 135256305746036) (lf 10268844167)) (node (lf 3154485291) (lf 112160387203096) (lf 3154485291) (lf 3154485291)) (node (lf 125908377215173) (lf 109964048269376) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 1130538760359821392) (lf 1892455) (lf 1892455))) (node (node (lf 9961448981879765196806) (lf 3359067) (lf 7305739412282139934768) (lf 9961448981879765196806)) (node (lf 62126769446929) (lf 117658213859356) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510062301325) (lf 2080894) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057627309) (lf 9445624755439914237964) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 99516339626117) (lf 7084252365015470014480) (lf 9076843028238220197958) (lf 99516339626117)) (node (lf 31339772796967) (lf 7084369473998944649260) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364884) (lf 891797948303196180) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8892402629997261095088) (lf 135249863294996) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 85837127663780156267462668) (lf 131951059927056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 112161863598126) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 1130538757407031332) (lf 15101304989) (lf 15101304989)) (node (lf 2056435) (lf 127554355527716) (lf 2056435) (lf 2056435)))) (node (node (node (lf 900803498022584452) (lf 3457325) (lf 8707655926492527198244) (lf 900803498022584452)) (node (lf 59926672416781) (lf 86871887822876) (lf 59926672416781) (lf 59926672416781)) (node (lf 127008023044231) (lf 7896161332227578953792) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911015) (lf 9445372553860781031436) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898509) (lf 3309929) (lf 8560226095687728234544) (lf 44531361898509)) (node (lf 132504104607917) (lf 8855220868584682405918) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395921) (lf 738675560435449868) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192058031) (lf 7305586271203111387150) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 30238650327059) (lf 6641602564839673528336) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076626847213796245654) (lf 109962706092076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951430) (lf 1130531059885998102) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 64328208916533) (lf 8707800032884510294036) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 999886538786652302) (lf 85772107743256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12684992669) (lf 7379517383576880857140) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 828759098861748272) (lf 14967038111) (lf 14967038111)) (node (lf 70927023611969) (lf 107763951239216) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 155653) (lf 141304358904033) (lf 130853695766576) (lf 155653)) (node (lf 29140078338053) (lf 86871619387416) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592287) (lf 8855301945472603127860) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 1130512369932877872) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11476770955) (lf 3457327) (lf 7231952429390097743908) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 6715389547731715719196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 126458200121478) (lf 8265105220901695832128) (lf 126458200121478) (lf 126458200121478)) (node (lf 1908841) (lf 8707529812508821061644) (lf 1908841) (lf 1908841))) (node (node (lf 10035389090457605750796) (lf 3211631) (lf 8707908134668730171440) (lf 10035389090457605750796)) (node (lf 132504104607889) (lf 7896017198347805163550) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192721) (lf 1130511268005314572) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762366017710) (lf 101164599672846) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615582834835) (lf 7822194185559232315408) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813337) (lf 112161729380396) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 1107970730551590934) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662517) (lf 107762206408726) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1155205) (lf 3350935) (lf 130855037943876) (lf 1155205)) (node (lf 1324114369164197927) (lf 7379508360984463310872) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 17114325167) (lf 116560312827956) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 1130533261190987832) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787531) (lf 3408193) (lf 9445624768634053771300) (lf 112709673787531)) (node (lf 61026184060943) (lf 7084369465202851627036) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012103) (lf 1638472) (lf 15638012103) (lf 15638012103)) (node (lf 1908965) (lf 140746884644876) (lf 1908965) (lf 1908965))) (node (node (lf 10134659219) (lf 3416479) (lf 8707800052675719594040) (lf 10134659219)) (node (lf 31339638464533) (lf 116558836432926) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080978823225868432) (lf 698140415144149006) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129722695761) (lf 9445471634152094990350) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7895918115861830975622) (lf 98965710602256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288703129) (lf 9372026947921477763116) (lf 106115288703129) (lf 106115288703129)) (node (lf 778315) (lf 15570526312) (lf 778315) (lf 778315)) (node (lf 16577781975) (lf 9002749780780306956310) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4765048839) (lf 3277079) (lf 140751448047696) (lf 4765048839)) (node (lf 1450151) (lf 8855301930079440338968) (lf 1450151) (lf 1450151)) (node (lf 1153027620231119024) (lf 131953610063926) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906709733) (lf 1130531063107223622) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046280383705464964) (lf 3391821) (lf 7674728331454972461094) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 112160655638556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827885064449117683724) (lf 117661971955796) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 59930162339885) (lf 9445525676248111906828) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 99516071190675) (lf 7526956208386795044880) (lf 8781695121958818873412) (lf 99516071190675)) (node (lf 134702591025301) (lf 95669054717996) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704818709) (lf 1130533258372415502) (lf 5704818709) (lf 5704818709)) (node (lf 132507192074449) (lf 6493929535256949604372) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 253979) (lf 7896107262643771342864) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 8855301942174068244526) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 1130504672546062372) (lf 1663131) (lf 1663131)) (node (lf 17248985273) (lf 8781541974282720559126) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1646727) (lf 3309861) (lf 7231871364596804927524) (lf 1646727)) (node (lf 11611234443) (lf 1245208) (lf 11611234443) (lf 11611234443)) (node (lf 954875284611965060) (lf 112163071557696) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7986864231) (lf 1130534364192292972) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938927759) (lf 3473761) (lf 8560172052492199690288) (lf 96217938927759)) (node (lf 132503030849709) (lf 6641602572536254922782) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132676) (lf 139652204838996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218401956012) (lf 9445795892225754628108) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7822122132367603810436) (lf 9371648630159615164432) (lf 9445831952908610863174) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 9371765739143089799212) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667603) (lf 1130538756333289492) (lf 7986667603) (lf 7986667603)) (node (lf 7986896947) (lf 7305649324896429572116) (lf 7986896947) (lf 7986896947))) (node (node (lf 990895282651873420) (lf 9371900831738748370960) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575925) (lf 1425454) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 1130511269750145062) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 140748495257636) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204357) (lf 17248821441) (lf 107764488110136) (lf 1204357)) (node (lf 1315106070263537668) (lf 9371657641756916432920) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 8523341879) (lf 7822320306140008218676) (lf 8523341879) (lf 8523341879)) (node (lf 140752589668572) (lf 1130531061630828592) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7453250302387237781643) (lf 3424565) (lf 9002839860469435924516) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 8855211860285916020764) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259987013) (lf 123158187999296) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 8559964867118130970636) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 97316511015053) (lf 3482023) (lf 7305793459875714990136) (lf 97316511015053)) (node (lf 7717953587) (lf 100066161770526) (lf 7717953587) (lf 7717953587)) (node (lf 123709085556937) (lf 1130517865075179532) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144045712696983726) (lf 127552879132686) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118208171548823) (lf 6715398548333900709904) (lf 118208171548823) (lf 118208171548823)) (node (lf 1405158271937314840) (lf 9371864818334892130348) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6510272585) (lf 16845684774) (lf 6510272585) (lf 6510272585)) (node (lf 134705544077493) (lf 129752439291926) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10000375941) (lf 3195149) (lf 114362497499206) (lf 10000375941)) (node (lf 11745419399) (lf 7084369463003828371480) (lf 11745419399) (lf 11745419399)) (node (lf 70922862534705) (lf 139650057355316) (lf 70922862534705) (lf 70922862534705)) (node (lf 133056612319460) (lf 891820488761327684) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 86321394720901) (lf 3547567) (lf 9445777891021384646692) (lf 86321394720901)) (node (lf 91277957943850287122169870) (lf 7527136358968959959068) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638077641) (lf 116561655005256) (lf 15638077641) (lf 15638077641)) (node (lf 1925227) (lf 7231862344203410636812) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 3441023) (lf 7674737355146901635140) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 139648580960286) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 738675560569667598) (lf 1728595) (lf 1728595)) (node (lf 70926084153425) (lf 7674638246268285353998) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 7896026205551422750854) (lf 7822239221555506102288) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416622745) (lf 98967723868206) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 16846258284) (lf 1810643) (lf 1810643)) (node (lf 140204310421687) (lf 7231871356900223533078) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1630343) (lf 3473693) (lf 140753058660456) (lf 1630343)) (node (lf 15637815461) (lf 109961363914776) (lf 15637815461) (lf 15637815461)) (node (lf 11953940565911115726917) (lf 116560447045686) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16443613413) (lf 1130537660177088582) (lf 16443613413) (lf 16443613413))) (node (node (lf 17043571204107) (lf 3178833) (lf 8707755006783841157158) (lf 17043571204107)) (node (lf 62125695688749) (lf 1277980) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306155323595) (lf 131955757547606) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429720636300764741676) (lf 9445561705045130936332) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117110136283283) (lf 8855121781696298680336) (lf 9445804930211334963268) (lf 117110136283283)) (node (lf 6936804533563976614036) (lf 7084360466799689891884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 1130538755930636302) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419347153) (lf 101165002326036) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269907) (lf 112159850332176) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 109962840309806) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 1130512369127571492) (lf 6510321741) (lf 6510321741)) (node (lf 140753999134904) (lf 9076843001849941131286) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 1253509) (lf 3227943) (lf 9002758795676143108132) (lf 1253509)) (node (lf 15771984011) (lf 117657945423896) (lf 15771984011) (lf 15771984011)) (node (lf 1630279) (lf 9371864829330008408128) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 5460875833932270125068) (lf 7986798631) (lf 7986798631))) (node (node (lf 711647915559436422) (lf 3162467) (lf 9445615768031868780592) (lf 711647915559436422)) (node (lf 106114751783057) (lf 94568603549726) (lf 106114751783057) (lf 106114751783057)) (node (lf 8707854107422429315212) (lf 131956428636256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574767) (lf 6493920524759159963662) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230220957885309060) (lf 7379409277394614468624) (lf 9445795929609149972560) (lf 7822230220957885309060)) (node (lf 135801968418967) (lf 7822284272944942678060) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 792718756635082774) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662515) (lf 7231916391796985692180) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960965571011592206) (lf 5829873772398985314328) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094074909) (lf 8855401021365870575662) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 1044926383417786406) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106302) (lf 114360350015526) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 80273610948740) (lf 3187075) (lf 129754720993336) (lf 80273610948740)) (node (lf 12148056197) (lf 7895981166252251250712) (lf 12148056197) (lf 12148056197)) (node (lf 12953575607) (lf 112162266251316) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 1130537658700693552) (lf 843877) (lf 843877))) (node (node (lf 42333143965709) (lf 3277113) (lf 8560172045895129923620) (lf 42333143965709)) (node (lf 8707655931444491223180) (lf 7379481341585722294300) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416069) (lf 112163608428616) (lf 5436416069) (lf 5436416069)) (node (lf 16175145191) (lf 96766418878476) (lf 16175145191) (lf 16175145191))) (node (node (lf 11879456909) (lf 3162487) (lf 9076680890955053170744) (lf 11879456909)) (node (lf 12282388627) (lf 8855301933377975222302) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 1130533258238197772) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946257) (lf 6125057700878335901710) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985488019) (lf 95667175669776) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 139649520484396) (lf 12416639157) (lf 12416639157)) (node (lf 6510256153) (lf 16845766704) (lf 6510256153) (lf 6510256153)) (node (lf 69826975031351) (lf 140747555733526) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221666949) (lf 3244303) (lf 134153707094086) (lf 13221666949)) (node (lf 15503515783) (lf 100065759117336) (lf 15503515783) (lf 15503515783)) (node (lf 11806492703664705601584) (lf 9371810780636921724982) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7047258181) (lf 1044942876092203076) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479126669) (lf 3293509) (lf 6789194543922755797030) (lf 112710479126669)) (node (lf 96218744414351) (lf 105563585773596) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 139651399532616) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 8781388846397831544844) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190509587) (lf 5756068777307456864272) (lf 9445624786226239815748) (lf 46731190509587)) (node (lf 93091568025198314593222676) (lf 9371909846634584522782) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309199059) (lf 792718756098211854) (lf 16309199059) (lf 16309199059)) (node (lf 111225898279995991998988336) (lf 7674728318260832927758) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3825410071) (lf 7527136352371890192400) (lf 3825410071) (lf 3825410071)) (node (lf 1515673) (lf 7896026214343152943150) (lf 1515673) (lf 1515673)) (node (lf 1827027) (lf 16510050422) (lf 1827027) (lf 1827027)) (node (lf 9372058511608756486326) (lf 9076590800270807924758) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 140753327095916) (lf 11208417415)) (node (lf 1908913) (lf 112160387203096) (lf 1908913) (lf 1908913)) (node (lf 117111747322053) (lf 131953610063926) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 1071971070926241872) (lf 16443547813) (lf 16443547813))) (node (node (lf 81604190059559036492267526) (lf 3211609) (lf 8781587019075087368230) (lf 81604190059559036492267526)) (node (lf 35737416605713) (lf 116558702215196) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510062301381) (lf 1835104) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307900154029) (lf 8560181039900245147660) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190661) (lf 6346382602065745772560) (lf 9445669823322025230406) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 8855247897879028072492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 1130500273425743892) (lf 134704470204565) (lf 134704470204565)) (node (lf 132506789224625) (lf 127553281785876) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10478164980977407000588) (lf 116557896908816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1466539) (lf 112161863598126) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 1130533259848810532) (lf 6241755165) (lf 6241755165)) (node (lf 1040507) (lf 107763145932836) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13490135185) (lf 3195179) (lf 7231916400593078714404) (lf 13490135185)) (node (lf 26941055131661) (lf 139648178307096) (lf 26941055131661) (lf 26941055131661)) (node (lf 1468229559387742214) (lf 131954281152576) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15638257863) (lf 7305550241306580729868) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206178758790) (lf 3178857) (lf 8781541988576371720240) (lf 783713206178758790)) (node (lf 11879686289) (lf 9371720695450234617886) (lf 11879686289) (lf 11879686289)) (node (lf 62127843418185) (lf 698139315498287116) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 82472901722126) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 30238650343447) (lf 86871082516496) (lf 9445795942803289505896) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 105564659515436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 891797948437413910) (lf 135804653068487) (lf 135804653068487)) (node (lf 9224480056519836713138) (lf 7305793440084505690132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 105014031999119) (lf 7526974227183351070744) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559197) (lf 131953073193006) (lf 12953559197) (lf 12953559197)) (node (lf 17114603743) (lf 1130534359494672422) (lf 17114603743) (lf 17114603743)) (node (lf 2105473) (lf 135251071254566) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 4630618117) (lf 3260675) (lf 108864805060676) (lf 4630618117)) (node (lf 125906229436549) (lf 95667712540696) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292335) (lf 131953475846196) (lf 12819292335) (lf 12819292335)) (node (lf 942187) (lf 1130512370469748792) (lf 942187) (lf 942187))) (node (node (lf 42334217805837) (lf 3506491) (lf 8560181053094384680996) (lf 42334217805837)) (node (lf 1433647) (lf 7527082315773431414812) (lf 1433647) (lf 1433647)) (node (lf 114912455614661) (lf 116561655005256) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145189) (lf 127552744914956) (lf 16175145189) (lf 16175145189))) (node (node (lf 936845489248256140) (lf 3342711) (lf 8707755016679445807160) (lf 936845489248256140)) (node (lf 1482805) (lf 112160789856286) (lf 1482805) (lf 1482805)) (node (lf 132505178546321) (lf 1130537656284774412) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856913457) (lf 7305649321597894688782) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118208171532423) (lf 95667175669776) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639129) (lf 117659287601196) (lf 12416639129) (lf 12416639129)) (node (lf 1549291054145634328) (lf 13288824902) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16577880247) (lf 7231862349700968775702) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617368583) (lf 3522833) (lf 129756331606096) (lf 2617368583)) (node (lf 12416508069) (lf 105563317338136) (lf 12416508069) (lf 12416508069)) (node (lf 869299194305118384) (lf 7822338321638029361206) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693605) (lf 1130534361507938372) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835717) (lf 3227975) (lf 8560081975002093977638) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 109961632350236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162629) (lf 139651667968076) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 9445480640251838119948) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801187861) (lf 6641512492847125954576) (lf 9002947964452679057476) (lf 46732801187861)) (node (lf 134702322573477) (lf 139648580960286) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 936833944174329870) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363565) (lf 8781587005880947834894) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12416393367) (lf 105562780467216) (lf 12416393367) (lf 12416393367)) (node (lf 516139) (lf 9371765740242601426990) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 17181925504) (lf 1728715) (lf 1728715)) (node (lf 17249001705) (lf 9445615753738217619478) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1187975) (lf 3178789) (lf 140753863966836) (lf 1187975)) (node (lf 3020251147) (lf 9371864807339775852568) (lf 3020251147) (lf 3020251147)) (node (lf 117111478853765) (lf 7822320312737077985344) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 1130533264412213352) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365067) (lf 3391835) (lf 7674674293757002055728) (lf 87420906365067)) (node (lf 11216124826914795126800) (lf 131951865233436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130306155323533) (lf 8855401042256591503444) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 8560226075896518934540) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108525670533) (lf 7379400270195359711248) (lf 9445777909713082318918) (lf 117108525670533)) (node (lf 31339772698647) (lf 7527091331768779194412) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 1130512368053829652) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445818464107209818288) (lf 140747421515796) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 103914386137229) (lf 1179664) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056363) (lf 116559910174766) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 792724804284579878) (lf 14832804045) (lf 14832804045)) (node (lf 2056427) (lf 129753378816036) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1138699) (lf 3506477) (lf 8781442902787499622436) (lf 1138699)) (node (lf 59926403915789) (lf 86871887822876) (lf 59926403915789) (lf 59926403915789)) (node (lf 126458200129735) (lf 8265096213702441074752) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577781959) (lf 5534689831825006821388) (lf 16577781959) (lf 16577781959))) (node (node (lf 44533509398543) (lf 3342697) (lf 8707800048277673082928) (lf 44533509398543)) (node (lf 132503030833297) (lf 95668115193886) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843418129) (lf 1130493675819008012) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735727) (lf 9076473702282449567758) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47830836371475) (lf 7084324422609508073488) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651826838) (lf 7822320301741961707564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 1130533258909286422) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1675403390463148084) (lf 9445669795834234535956) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 999903581552459926) (lf 9371648634557661675544) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864795044384964764) (lf 100067638165556) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114587295) (lf 1130504673351368752) (lf 17114587295) (lf 17114587295)) (node (lf 70926084087873) (lf 108863462883376) (lf 70926084087873) (lf 70926084087873)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 141304358772929) (lf 134152230699056) (lf 1161938600137375748)) (node (lf 55528894341157) (lf 7895918115857467949080) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523358271) (lf 105565196386356) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474257) (lf 936845489918836784) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624254603) (lf 3211569) (lf 7305739405685070168100) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 7084324429206577840156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1646665) (lf 8855401031261475225664) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 82472767504396) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1225023082331250702) (lf 3260783) (lf 8781695110963702595632) (lf 1225023082331250702)) (node (lf 8855301943827497320592) (lf 98966650126366) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12396716465226405969936) (lf 891797947766325260) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1080995317913796782) (lf 107761669537806) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118207768879251) (lf 8855211853688846254096) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558553) (lf 7822338316140471222316) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510272597) (lf 1130538756467507222) (lf 6510272597) (lf 6510272597)) (node (lf 16443547861) (lf 108861718052886) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1220741) (lf 3482023) (lf 134153572876356) (lf 1220741)) (node (lf 1324114368627269638) (lf 98966247473176) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 17114325151) (lf 117659824472116) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 1130534360702631992) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 3473729) (lf 8707908128071660404772) (lf 95118293049483)) (node (lf 61026049810447) (lf 100066027552796) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035269) (lf 139651399532616) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145161) (lf 6125057699778824273932) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013707411) (lf 3359103) (lf 9076734934150581715000) (lf 12013707411)) (node (lf 64325255864357) (lf 117658348077086) (lf 64325255864357) (lf 64325255864357)) (node (lf 1080987069898653840) (lf 1130485979371716622) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129722695729) (lf 7674593210272011567118) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7896026205551489900690) (lf 98965710602256) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953526453) (lf 139649520484396) (lf 12953526453) (lf 12953526453)) (node (lf 614427) (lf 16846225512) (lf 614427) (lf 614427)) (node (lf 16577781943) (lf 9076536757075279380502) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1171591) (lf 3375389) (lf 129757942218856) (lf 1171591)) (node (lf 1515687) (lf 105563317338136) (lf 1515687) (lf 1515687)) (node (lf 1153027620096901296) (lf 1490998) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443580645) (lf 1130533262130511942) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980976582794) (lf 3457357) (lf 9076680881059448520742) (lf 7527046286980976582794)) (node (lf 1450033) (lf 116558702215196) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 131955623329876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749317144652) (lf 7231952416195958210572) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 117108257235091) (lf 83572547584016) (lf 9445777908613570691140) (lf 117108257235091)) (node (lf 103915996881045) (lf 8855220876281263800364) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852433429) (lf 1071934784021946382) (lf 7852433429) (lf 7852433429)) (node (lf 141303419363537) (lf 90169885884436) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 221203) (lf 8855337954478412857360) (lf 221203) (lf 221203)) (node (lf 1548459) (lf 105564793733166) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 882795697320525860) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17248886969) (lf 9445624760937472376854) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 10268844165) (lf 3326245) (lf 7305658340891777351716) (lf 10268844165)) (node (lf 15772000427) (lf 139648178307096) (lf 15772000427) (lf 15772000427)) (node (lf 1026932878649892996) (lf 7822338327135587500096) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449927751) (lf 1130537662727225452) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911371) (lf 3490145) (lf 8707746005082144538672) (lf 96217938911371)) (node (lf 12953460911) (lf 7084324430306089467934) (lf 12953460911) (lf 12953460911)) (node (lf 8117504253868195217548) (lf 131955757547606) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 9445831921022773657612) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822230220957885309074) (lf 6346391609265000529936) (lf 8707908152260916215888) (lf 7822230220957885309074)) (node (lf 93696104730989123407855638) (lf 7379562415175108132908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667591) (lf 16845553686) (lf 7986667591) (lf 7986667591)) (node (lf 111830139851395719213236274) (lf 8560027921910960783380) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 8117414155484147122316) (lf 123154966773776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 139649654702126) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1130512369261789222) (lf 6510338135) (lf 6510338135)) (node (lf 141304358953199) (lf 96768163708966) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1138823) (lf 141303419248833) (lf 108863999754296) (lf 1138823)) (node (lf 12148121765) (lf 6641602569237720039448) (lf 12148121765) (lf 12148121765)) (node (lf 4228243487) (lf 7896107282434980642868) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 1130533260654116912) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1155085) (lf 3424567) (lf 9076626836764408348708) (lf 1155085)) (node (lf 130303739076749) (lf 94568469331996) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416071) (lf 131954281152576) (lf 5436416071) (lf 5436416071)) (node (lf 1621353597059760200) (lf 8707538819708075819020) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11879456911) (lf 3539315) (lf 7674728341350577111096) (lf 11879456911)) (node (lf 12282405043) (lf 9371765731446508404766) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579145) (lf 1044920335097200652) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 130851414065166) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834823) (lf 7084333429808762830864) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719541) (lf 116559775957036) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510272537) (lf 11811553307) (lf 6510272537) (lf 6510272537)) (node (lf 1103514964915290292) (lf 130851950936086) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074117765) (lf 3244301) (lf 127556637229126) (lf 11074117765)) (node (lf 15503581351) (lf 7527091320773662916632) (lf 15503581351) (lf 15503581351)) (node (lf 11806208975238779568176) (lf 105565330604086) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 1130512371275055172) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743109) (lf 3178821) (lf 9003074047650059616292) (lf 95117487743109)) (node (lf 97318524510351) (lf 105563585773596) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044949476249747652) (lf 117661166649416) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976939) (lf 7305649320498383061004) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161436819) (lf 3473791) (lf 8707755023276515573828) (lf 14161436819)) (node (lf 93091568025198314593337380) (lf 116558836432926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7718215763) (lf 1130493675953225742) (lf 7718215763) (lf 7718215763)) (node (lf 70926084153393) (lf 8560081961807954444302) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1253401) (lf 7896026197850478526480) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 7084369475098456277038) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 15973179502) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 6789194535126662774806) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 10134610055) (lf 3490077) (lf 130857722298476) (lf 10134610055)) (node (lf 1515685) (lf 7822320290746845429784) (lf 1515685) (lf 1515685)) (node (lf 11953940561512800755716) (lf 9371900852629469298742) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906676933) (lf 1130538759688732742) (lf 15906676933) (lf 15906676933))) (node (node (lf 17043571204103) (lf 3244369) (lf 8781541983078813581350) (lf 17043571204103)) (node (lf 35737416622097) (lf 139648446742556) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724082829) (lf 1753174) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429734148748914294828) (lf 7305793435686459179020) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 86321931657349) (lf 83572547584016) (lf 9445831951809099235396) (lf 86321931657349)) (node (lf 9002857885867424759972) (lf 7527082324569524437036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319253) (lf 16845537300) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303419347121) (lf 107762072190996) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269899) (lf 8855355968876922372112) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 8855337970971087274030) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 1044925283906158628) (lf 6510321693) (lf 6510321693)) (node (lf 135256306679992) (lf 91270471270436) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13490135173) (lf 3260711) (lf 9076545771971115532324) (lf 13490135173)) (node (lf 1053937981860438154) (lf 9371909843336049639448) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1468229559387750471) (lf 116561118134336) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 6912794663) (lf 5534662810227242549260) (lf 6912794663) (lf 6912794663))) (node (node (lf 783705509597364358) (lf 3195235) (lf 7674737344151785357360) (lf 783705509597364358)) (node (lf 132504104607919) (lf 7822194193255813709854) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854109071898083468) (lf 139653010145376) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438324271) (lf 6789068429939049660430) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1237015) (lf 7526983229984559317008) (lf 9445804936808404729936) (lf 1237015)) (node (lf 105015642742935) (lf 7896071249239915102252) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 1130500273559961622) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880275) (lf 7305703368091958116372) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551960982613777399830) (lf 6346382606463792283672) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 117659421818926) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 1130531060959739942) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099733975230) (lf 127554489745446) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1089541) (lf 3195139) (lf 130854232637496) (lf 1089541)) (node (lf 15369412773) (lf 94568200896536) (lf 15369412773) (lf 15369412773)) (node (lf 12953575599) (lf 112162266251316) (lf 12953575599) (lf 12953575599)) (node (lf 876645) (lf 1107982275759226928) (lf 876645) (lf 876645))) (node (node (lf 42334217707533) (lf 3359035) (lf 9002893903664964468772) (lf 42334217707533)) (node (lf 8707709976289488486540) (lf 95667980976156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874309) (lf 8855355999663247949896) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 101164465455116) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14026940557) (lf 3211639) (lf 9445615772429915291704) (lf 14026940557)) (node (lf 16308953267) (lf 105563719991326) (lf 16308953267) (lf 16308953267)) (node (lf 132505178579089) (lf 1071941932861472780) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946225) (lf 6493992582353198022670) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118208171532435) (lf 7822203192758487072784) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526455) (lf 8855392013067104190508) (lf 12953526455) (lf 12953526455)) (node (lf 5704851481) (lf 16845832248) (lf 5704851481) (lf 5704851481)) (node (lf 13798700558169410289718) (lf 6125057705276382412822) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221798021) (lf 3408145) (lf 135253218738246) (lf 13221798021)) (node (lf 100617059360903) (lf 9371765728147973521432) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806492703664705568816) (lf 109963377180726) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7047258149) (lf 1130531062973005892) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552868493) (lf 3342661) (lf 7231916401692590342182) (lf 112711552868493)) (node (lf 131403384971407) (lf 7527172387765978988572) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772246155) (lf 116561923440716) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 9002749775282748817420) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004497941) (lf 5829855753602429288464) (lf 8560226106682844512324) (lf 29139004497941)) (node (lf 101716973740197) (lf 123155906297886) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 882790748645785614) (lf 14295916691) (lf 14295916691)) (node (lf 111225898279995991730552880) (lf 9076689875064563744782) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3825410069) (lf 105562780467216) (lf 3825410069) (lf 3825410069)) (node (lf 516157) (lf 8264961095818015064110) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 16846340214) (lf 1827019) (lf 1827019)) (node (lf 17249001717) (lf 7231952421693516349462) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 13355901063) (lf 3473695) (lf 135255903092846) (lf 13355901063)) (node (lf 1908921) (lf 7896125281440327368728) (lf 1908921) (lf 1908921)) (node (lf 125907840344261) (lf 9372026953419035902006) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 1130534362313244752) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961376916589078724614) (lf 3277145) (lf 8781695105466144456742) (lf 9961376916589078724614)) (node (lf 62126769446957) (lf 9371900838335818137628) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306155323589) (lf 1966192) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823949) (lf 8707754992490189996044) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108257235077) (lf 6641530507245635469328) (lf 8707908146763358076998) (lf 117108257235077)) (node (lf 9002857885867424645268) (lf 98967589650476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364932) (lf 1130504671472320532) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419117745) (lf 129752305074196) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10478164998020038606868) (lf 117657408552976) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466523) (lf 7822338317239982850094) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1130534359360454692) (lf 15101305045) (lf 15101305045)) (node (lf 1007731) (lf 108862657576996) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1646737) (lf 3375405) (lf 7305703376888051138596) (lf 1646737)) (node (lf 26941055082509) (lf 6346391615862070296604) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023060679) (lf 1572928) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 7674485122781442850828) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 3211625) (lf 9076689893756261417008) (lf 1187857)) (node (lf 16174686381) (lf 7084333437505344225310) (lf 16174686381) (lf 16174686381)) (node (lf 44535388905489) (lf 10403020812) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192090799) (lf 6051207674188580175886) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47830836387863) (lf 9371657637358869921808) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 9371810775139363586092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 1130512368188047382) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 8560172037099036901396) (lf 2007157) (lf 2007157))) (node (node (lf 122606218043535) (lf 85772107743256) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685058221) (lf 9372026949020989390894) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 1130537658029604902) (lf 15101321375) (lf 15101321375)) (node (lf 70927023743073) (lf 140748629475366) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 2483200005) (lf 3285391) (lf 114362363281476) (lf 2483200005)) (node (lf 1026919682631049348) (lf 7822203197156533583896) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12819292319) (lf 1474612) (lf 12819292319) (lf 12819292319)) (node (lf 1594336947366314084) (lf 936849887965347896) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 81000834017446539126980612) (lf 3522875) (lf 8707755005684329529380) (lf 81000834017446539126980612)) (node (lf 61026184060971) (lf 98966515908636) (lf 61026184060971) (lf 61026184060971)) (node (lf 13490512069) (lf 117661166649416) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 129751768203276) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1204243) (lf 3449251) (lf 8781541992974418231352) (lf 1204243)) (node (lf 31339638579237) (lf 8855355976573503766558) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353681) (lf 1130538755796418572) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084202545) (lf 8560027918612425900046) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 118209782210711) (lf 9371729694952907980816) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515703) (lf 9371909854331165917228) (lf 1515703) (lf 1515703)) (node (lf 1549285556453179416) (lf 16845946950) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 17114783975) (lf 7305649325995941199894) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4764852231) (lf 3522835) (lf 130855843250256) (lf 4764852231)) (node (lf 1368229) (lf 7822284261949826400280) (lf 1368229) (lf 1368229)) (node (lf 9445602264933595545776) (lf 112162400469046) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852564549) (lf 1130537660042870852) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552966797) (lf 3260743) (lf 9076590809066900946982) (lf 112711552966797)) (node (lf 8781442908838841073806) (lf 9371846795140289593372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388872717) (lf 116561923440716) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 7305703363693911605260) (lf 1941613) (lf 1941613))) (node (node (lf 46732801122309) (lf 6715299469142098378768) (lf 9076734940747651481668) (lf 46732801122309)) (node (lf 134702322573461) (lf 6715398563727063498796) (lf 134702322573461) (lf 134702322573461)) (node (lf 1089988771796639890) (lf 1130517865209397262) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507192107217) (lf 8781695092272004923406) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12416393365) (lf 9371810759746200797200) (lf 12416393365) (lf 12416393365)) (node (lf 417835) (lf 105564793733166) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 747687708499165220) (lf 2056403) (lf 2056403)) (node (lf 17249001657) (lf 7674737329858134196246) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 13490069639) (lf 3195173) (lf 140753998184566) (lf 13490069639)) (node (lf 7181017131) (lf 116558433779736) (lf 7181017131) (lf 7181017131)) (node (lf 125908377247941) (lf 8855337980866691924032) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986815079) (lf 1130534363923857512) (lf 7986815079) (lf 7986815079))) (node (node (lf 96216999387275) (lf 3318163) (lf 9076626843361478115376) (lf 96216999387275)) (node (lf 11879702701) (lf 9372026939125384740892) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629957) (lf 117661971955796) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218402152652) (lf 8707800028486463782924) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117110136348821) (lf 85771570872336) (lf 8781713137456840015942) (lf 117110136348821)) (node (lf 65424767508519) (lf 100067101294636) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 936833944576983060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464106941382832) (lf 6125057704176870785044) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 846763051944411276) (lf 139647641436176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056347) (lf 117659421818926) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 1130500274633703462) (lf 14832803997) (lf 14832803997)) (node (lf 2089087) (lf 130852890460196) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1006739467) (lf 3522861) (lf 9002803831672416895012) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 9371657643955939688476) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117661167575174) (lf 8855392024062220468288) (lf 117661167575174) (lf 117661167575174)) (node (lf 16577781927) (lf 81373255860236) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398541) (lf 3178861) (lf 8781587024572645507120) (lf 44533509398541)) (node (lf 12953460881) (lf 9371729702649489375262) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192777) (lf 747682759690207244) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485231) (lf 90169483231246) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832447049751) (lf 7379472327789397770256) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 8855337969871575646252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 1071941933532561430) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13724904574675183108148) (lf 90170020102166) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 999903581552459918) (lf 6715326495137909162008) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 100067638165556) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 882802294390292528) (lf 1843297) (lf 1843297)) (node (lf 17249067249) (lf 114361021104176) (lf 17249067249) (lf 17249067249)))))))
set_option maxRecDepth 524288 in
private def p36299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x246441a5309801a00240d1530780120692982c663008208a2981c12103620d74114818110de21164848844a603014c24052ff8f421e8c0d34357842a05841a9c357078a0d4a97ec1c50faa17a420987e1232e07ba97dc5d725f317cc30552f7831a17ec2bf52f582a6177c2ad52f38a1a4bb2925cc0703570f941f38b56834f06ac00881a69e9b1e8c9254f43a5e63d340da8f42a5e706dc0d98f82a5e304940b152ef8a324b6a976c5d70c151ba600980a923511b9637486230dc921ee486887aa5d7078409291a890ff22b443f52e98cc21a3a973c7b70ab54b9612d82aca5c7195c10f52e184fa2d4a2a6c54d0b8d4b7e04180c083ff0f241e185f703fd4b7620e8374a5b7202430852d9824a069296bc64f09c21ba295bd2b70d1d4b5600d827d04154b4e0928168a5a3057c1a852cf810603aa966c08301894b2e1f087718ee20c6a964c5b907c14b1e87e90ff0e2243ea95dc14b25754b1633f823aa587203430852c181de09940418298a57f175c2ec846a8c270ec422246118c2616ac308489f92660f04456889ea57b0d9c496c92d111f247c44752bb8bbe10da95cc2930536099406152b791ea4a0423841e58392079295ac3b108794ace2fb860aa563093c3e752af8106030a956c1cf0392030a955c5350ee924464918910a553020c07652a78fce1c0a952c26500294a8e1af8228a543105c21e529f853a1c1a94ec66f08e14a6e0228472a533218c489c90912254a5e18783e0a52b19ec316526b808e49aa949c24f0521222648c8888a5231a34947c227251b1c2447a48d191be2342945d28111994a26008801301d94a1e71483251ac54a160158468a50718b43ed876f0b8d4a0649088b8a4ff012403d527d85761c1a93dc94b127e05fc49b52798c6a125c2275277905e218293ac70704c60f82939c3250c6e007c10652718c6a1264347526f80820d74113926d871621a44908890a4d7098c04480eaa4d349a407f80f91e1549a673880fd1d35499e0928164a4cb06342fd8200819317f421387f0818f031c00580c8a4c713ec08251a7883e469a677c5dd08aa139a676c7d90bf21ecc3f74c8d838a102c0ba81ee8b47180c21a84c991ce23a445441fd839607f2262c4c50b461322223c41b0fe105b66468ced0ff233ba0b3c167001a05b2222c44707861112930c03508c9497e29d80110afe15f440cc67d0901205e0038819102d497635c84b8a4ab015c92a525b8fb21e643f785b50ee9496630187e324af249c47051d185c2474292ac5792401494e21287f2a4a31924231524f8e3a1974348524d8c6e082a925c4210fd915462a585510b8d49263cb86190d1d48960009224a48f0c5c1f052458bba13aa921c78b0f9d490633a8482a47f0c3c1bb523d806a05a291dc85f112548e600981a491af248447a481f903e235c2cf5237824a06a23f9c7d90fe522564848894a46b14cc2e35221a442167a919d2310d1d35266a58d490b8d48c642f88f6a45f195c01b8466916b237c45a522d91aa217e491885ea4571284914c6750901219e019834b02d120964128866a44f0054046c1cf0119489631a868f23c61142911c095012e2a32910c8f9243f242446b521d811603b290dc681057948663fb8ba2a4130cf432a876d0f1d216e10880149057216c301882b11d521469048850a42f1bac16052158d661c0a909c7d9047619ec33f87f2a4231a04240520f824a068a906c50d0c1546162ed9184a4170fec0f1520992522382903c15d02960052902c14702ae00520f1c5df03c5480e2ee8558a40319f424251ff8d0212128f7c1c923dd47f6340823aa3f70fd422151f98bb2143427351f78a66157a417c919105d47b60e491ec9083242442049039232240a8fac5d909cd47ce49188b0a3e321244714879924a21e28f7c5e123db0fd40f251eb916a237c43251e987e647228f3c8b1124623528c3c5e1230d47961d886ab0fa11fb63ec87eca3c722c449188f6a3c3072c0e780eca3bf1acc37051dd85ce473a8edd0470e2e41228ecc2630579475e13186dd04260a4a8eac6290c561c0a8e9c6210c461c0a485c16108c21582413c827121547461f9843ca39f0ebc21e5191874a46428e6c37f07aa0b128e5c0bb03c947261318296a38f12d42e351c5914a21264928848a387032c41dc8a9020a20a6414883aa3830fdc13182df041e46fc26e8292a37f083c1fb8290a37b03a40ff51bb866246e6452888b924a222a8dbc2db086946d633c91b380ae12028d8c30f235946be1f48abca35b098c1fb83e0a3570fe40a88436a35307940f083f902d1469e0e5818b03f923b632984688e172174384c92110d103ce38486270e1503c6078800f01e510c64998431115720ac4554815902a23b430f4885921a2212440c929110146960928014a347072c0ff51a18a66156a8cfc04701d946760e282db080a10d40f8919b914646664948850a32f24c442cc8e910b1249e4948926a32b0f141bb5193874646461f8843ca31f0fdc149518d8c3e23d449088eca31710d48c4c9271252228a8c3c1c9017e46161fd81e4a307100c1f481c3059210d404988a903b24606414884ea2ff070c04981d9087304144248925106d078e0e4815303c510de0e481e2876f10e41db8436a2fb070c2e783e903ad45ee0e285eb080a07ba8bcc4b309c945de1c38401086d) (ReplayFast.packedGroup 6 0x9249e64ca1897e49e23b4c7d30ed21f42241d3d10092120c64f8a4d036e163c7a3936119414f4602491a988fe46a29e7c491091242529e6ceff1fae3f3c7e893cb807e475a99cd339253946f63198692a2ff193c23350a7807e3f863308731237924a6398872b214d2496330939a8907120c0d781b900e63bfc7ed8fd71e8e00fc330939b08e23f54940892911ea180447986911fca3f8428289c50ace1edc7f144838092120c9b9917f0cf23bfc7ed8fcf1fc63f7c01e8924906741dc78e90671eca3abc150803d003201fc06c8833261621b411183590352047c40b53ab891e3f5a9d1c80b08894e660508014a6f74f0c7b08eeb23ae3d7a9bac80f08894d8609292d903524d5e20f93558bee468a9a7c80d08894c4e2ed83f903c94c3e4008610a5d7176c0f0528f81b24c3411351d7a53a19bc1509338a39712542479092a37b11c494088f50d2121064208006924b1c6c49251a98936123c84e517f8d02120a494c66108e222fc940921f11ea168497485410c5e11a2492c663261d248e0e492ea924307248d4491f87de45fa48dc663274524663189374921f198c947490d8cc64e62485c667269d2426022936091e7124c9bd48f18e2e4d52474c04126ad239e022931291bf177448541d78386075a0f5c1c503d507c60e281f091bb17848e541d9838607620edc1c303b5074e0e181d283ab070c0ea41f3838a07ca0f7c1c503dd07b60e281ec91b7108c8de47e58faa1f923f0c7d50fc1236616f91d68fc71f543f148ad89324eaa091c8ad024520f6456883c919323a447348a191d22322411c8a11045208646f8820919f237c46c48c191be2302463c90d118d20e64868838911b247c446483f924a20fa40ec9251039231649288c48b5324a42d4489b9212246a44cc919119d09864918260905b248c41648139242204a3b3c90f0ecd187e479861e90eb23c430f45a991b616a241fc8dd0b510f0644d83c0903b22641e0426190ea0982091c83f0245001e40e80069037206c00348139026001a410c821000d208e4118006a79318ac370535f83924d7a9e3c5db25654cf6022933ca5571f6c95552d58c7a4b5294ec045253949960e59264a3a3105c8e844478fb2111a8c2c1c9230904c60e681308eeb1f6c3ba47eb8fb21faa3f7c7d90fdd1fc63ec87f083bf07240ef41e1839207820f3c1c903cd1af63ee86bc83f7072c0fd4201839608020fcc1cb03f14dce33e937299db108467640c98fb203228fec05923f94f16331939aa78700fc0228f14a783136423353bf87aa0f3c1bb53258cc24c9423753bd8a6615ea9ddc18300294ee606e8014a73712649cd53b78ed21ed29dac635272f198c9cb822885370cfc1f04295852a0f1c14d53b38f521f3a9d8c49f09014ebe0268484a75b1c44344539589324e529d5c02127294ea600980c0a74f0134998c679090146c632f9397262d235e998847090d3198443488d725d10d0e3278342913b10748d8484f909e0f04474889ca74b0c740b44873914221ca45cc5ad0af521a643488b9045211cc1ac8563035120d648c883501ad4a3e92782a3251d4e8e151871d25214e860d4801301dd4e7e2fc9252a73b19dc359862ca737008493891e3272949662f49258a7334a8c9cbd28d0d1d4ade31a8661256d1ba62f086e8a72b18d498c5393a38a10ba9c8c12d0a7d4b5e14592d6a3ff01648ff45538252171a2a6c5530a994e3e2b48c9e91fb197c47e538d8552089a9c5c66326a14e263308470a69f4d3c1549338a49301541b992c491fb23f448e9248a70f138436f53858ad211ca9c1c66326754e0604385c6a6ff014c242537d8c6a197438e868ca6f718cc97452a78d664a9a9bcc6b50b8d4dde35986dea6eb1c9c346456f8aea15ba9b9c0570af2120a981c04126054dc62ee855aa6df19d49b6c04d090124064918900a4db0d7c93692a290632484418535584f618ec2619354912f24a444b83c0a6d71a943164141824206cc2a2802102814d862b49360a6d318ac38353618cde4d841ae933ca6cf009c03d53658cea1294240534b8f2e4d2c43945618f520dea2aec55d0b5a158246ac04511a94d8e3d48580a6c34cbc239535f8bbe07829aec6230e0d4d6e2de85b70af54d661e382ba9087248442153578c2a4d461ae8228868700c49a8433986860ce41f048d5a66e4cbc95148b19162151449188d50b414d5635786c8a6a70a740775239a47203b2989c36526264cf4997d32f11814d4627084668adf15bc2e3534f8cce11c29a6c7990c594d2e450891c91df248c477861e922b248448a5349810604340774005800a0602951c66d25451b8e35986e2a68f1acc3835237837648da9a2c73b0ce21c1a9a1c84910a54d0613583e0a67f19b41b28228a67b19bc114533b8542089a99cc8c1265e089a99bc66b0ace11ca99ac4270bfa07f298ad31510e54c169369304a667198c1ae9305251a4ca2998d1f311754cbe46f8870a65b16dc272532b8516138406253298c621a3a993c6770f6a18ac38653258d1e4c8e94088f4a6430a8c113531f8c7e150c2284583893e4a122c0c5810b6a160a908c05924214c76299857ea6371da4329862ca6331514228531786ca4c1298ac8a111fa1a2a989c66b0ada11ca1bec04d09050dee1bd83cd06f94c46012810b25994c3e1af8229251a1a42986c86d2617)) (q (ReplayFast.packedGroup 6 0x3bdc78a8f1b0cc618d49cd8eeb024a48dc1ac8391272e05a42a092249d133f3c08f8e8920e9047e9c18731023d3a26331803d0c6a49c49cd939711ea0d6438493831f3248dc7b040d781ae3f6a486c65b0909035e06b82530906121c4868f151e320104331938b06ba21c44609397090e18d478d849f270a3c72486c0d709063f647e78253121a3a2412990850c6a198c03284870d1e46c447a908f25024a7490090869d13198c01d8079090e4e2c1ae870911ea05bc0da92711d120dec84c856b14613a2634786150c6618d439690970f6e426a486c25300f201dc243849f121a421c473929d211e4a0447a88f3211a1edc30a872d21212436331803b02de4e2c1ae88710e12230447a929d27a606d448686151d5e1cb407d90a5127e1edc1bd40d781ae3bfa419c8f50d234a0494e411f8e121a4206bc2530906121c7ec80d71f423e5c7cd8663023e3e7c94e928111ea20cc74489491f393a26243861526521c3c96b8fa29067121c7cf929d250223d49b088331f423a2407d88f31e8e3e943db8fa8823f094c0328487093e48049ee40d78906047c06b84ae9d4f109c740c5fd2345252631a868e81af047c06b84831fb6094c032807900ee01c42438fd91292421c8318661253a4d84940835911ea06a4009932b1296422a4a4c4871292419c01f866108e24a0447a861526521c3c96b906a92934fb44a4494b8c621c94346494980ca01e4243890d06b225240d4490d807a08a4486870911ea185438792d6929301dc03884871fb2004c995890d06be3f5c94e928111ea185499488f30e5a42c485787b72165243601e9397045218c4438909f11824a7208fc2530906019403c8487093e047c8319089210a00f431a890d024a06a41ac9396921b42243318f62823f047c7ed48d78bb2139208fc11f1f9d205e90f85a0823f198c01e8fd50c6a4ed49cd890d06b206a409292551ed1035e129848300ca01e42438fd91292205c4a5811f1d02035c83388d720c93a067578ea71d5a4a7431a9281106b23d497440d780fe00f49f680d7212600747e9411f890e01e440b806500ee01c408f81b7106a3abc7538e81024a3d9c9b0483581f601fc75590671ebe00fc330847125b222f40f488349d57035c7eb494ba10e418c06b8eaa902f427483480d71d61047e08f8eaf1d4e00fc46a8661253a242c75c92811d6a19dc47a88f326523adc75986b32635047e07d894b102e00f49f680d7023e04940d48359272e08a4319886f214222542aa93a50715205e833803f0ace19842388f4720de4a0483888f50f6e23cc836411f80fe00f49f680d71eca006440b835906be06a4851811f104223ec30a868f0e5a18cc85287b72141205e00c93ed007a01fc07d822910d6205c08f81a503d241ca06bc03d00fe03ec94e9361117a0d6498581a703d2035a4a4c2530906019403c807700e23f6424f8948a79b47cc47b92709fa732844578709102608a408f8f6786b206a27a3c72d0c0214244688614929325247a381251ece4b627a3cf47036e3f4a4a4d3cd129206947b3c1a9002a107c92a91a3277e16dc0464949823e04940968fd512923d7c7408f67007a01fc00e93d892933f542a289490ab217749ea8944a7f7053409853f98c661a3a650c01d19414fde3988614a7eb18fc22853ab8a0e1a3425d93aa90371cb484140d9903603629f9c02b27e3192423353ef81fa3f429f6c6630cde42724d7c93f02ee26ba947c2a1251d4c3607e930ca7d70fd421b53e9883207e29d5c62f08cd3e9e2b38fa6890749049d58482a7cf3e5c01e8f9f23ae3e629ebd3d71fad3d8e8428f63273642229f2c31102614eae92093ab1fb14f8e18a8130a7b34f64650481ba616206a9f0c5dd271f15642de84e69eff16dc30548d78cc200fc00e88d71941120e2418f7f271e3f5a9efc5690ad6428a459c89911654f767d08f9b1f3a3e9c7cb8635007a2432349c46708ca194c2ad469191ea185634986150d214f6e2fb81faa7af15a47bf53d39f3e42748439067214200ec1ae8633272d4f3e2aa88eca483013423f51cd809a49028e5c5fd040146a625a808c9b97372c6e685c69d5310748e6437f87aa0dfa419c35d06be3e9a241d1a9049209542418069009200349e781a906b2472c9208027004a3f6441993611d523c52419cf1d1d5e03ec41953cfa396120c01293cf1fb1472e02491a92482120c01591cb1fb146a69e98049090600340d481a5083e3f64015802523524f5a9ecc813115d4f5e7ec91a30b5616dc2738c951faa4f5625f8e92a7a73f64241802b004a46a49e7c06713864f3677f80fb1d2546a602491a89d53270c07e80fb1d52091475353c3a3c64f4a9bdd28d27a546a623f93cf213a125c8495073807a035c985886d04524cf4331909c8907120c83982571fa541ce7ec84832352012423f93c300f603dc9bd93cd048e3c64844908720e600fc398866108e222f4940889911ea141c34693d3097618bc2339084a79b11fc9e653c3837a3f4a9bdc2531fa546a602491a91fb1230e83088c326c24dec1ac923691874f0c78b90611d524a749b0807f0032230c1ac8823023e06a29c1c03d2705234646888faa7a718d434653d1807a243a986c03d0542089c98680daa6c34a74997d32f267946568ca843e8907120c7ec427584ea0c8440e44838906012423f93ab04aa) (q (ReplayFast.packedGroup 6 0x5fc3f2919703e5485e0659216a8b30e9c220530b87624c2aa2bc7a30fdd51562eb9338a8a708ac15e545187ea11028f7c0b523dd513e1738442a89b105c1778442a897096c1668284a89317d4400860ca88f19543e754458ffe1bf47a65443846e4b72a20c6d90da618b2a1fc4070fc13c6620a8f18a69f0ecc9a7543d8a2a17643055437815e50daa1dc20f069950e637687e2a86f028c00a5435861e0d42a19c5b709d550c63278468a85f1e440b7837aa8372024a0d542d82b2156aa15c5db230a10dc01680a702860052a14c88f10a9509e3298466a84b176c21b54238dfa109415e8051058150661fd9418a84317d4305541f8a6e04c2a0ec0e30575506e28f8610a833176c93c541787661102a0ac20f069d4e1e1f982e1270d504e299857ca8230beca07c80b27fd503628f8cd6a8170ecca04c2f30889501e7bf84eaa80b05641a8540380a20052a00c62524754ffe1d98444a7fb149430853f59016110a9f7c3b127454fb636d80b7052d184e3fa8612a7cf106c4018442a7bf015c90748b18cee22c29eec415073610f29ecc5f7234d227e3ea87950616227a9eac41507361102995c42326554f4e20987e1279f465c0f853c38cfa11f29e0c13703ad4eae1ea8292a74b17d4990538b82be10da44fc89f0fc94e1e20b8442a70b105c160537b8f2a1f829b4c80d26414d461858896a67317cc306532b81ca4d52990c5d70c194c361d7930b85fe111296bc2ff101a184a947c0e5058149ee33e936c918f231c263527981660792931c29104ce1b7a91dc62b0dbd48de0b792338f220de28f6c22b0575478e2ed91eca3af176c0f251cd80ae11fa8d8c415073211028d2c09701a20b2c0f8926310af20e442b50b38c863f4a858c1b925b142be25291cca0cb41ac1939064a157008c83591eb263d42a602791a4a14f19bc11350a3824e0c6a850c12902c50f061568885078142760299330a13315249fa50978cc61a3a84ac66324e121de44b8877050942463149368a0ff195c83f490b8c86242a847c5fb234542361f0876d8eda0c6a845c895071542260188464a10f18dc7e950858d7609ba841c1290a7d420631b865d0e3a1a247e9507f806e11a283ec643089e082c25d8271259941ee32484a720e941e601a93cea0eb00c49e050738c823f4a838c669264141ae193906aa0df015c914506d8c86113a250c675094141ae320820ca0d312cc35e5067861e0de2832d23b071512862509300a0c71cc4248868ca0c312249e54fe187f2077a759ceb3089d3f56023810b01063c8a7e9c01b04ee082a7e7c021064a08327d4c04126a13e76011848d1f3a08327d3c30f083a0de27d2c5ab0afd3e8e1fb91c89f43061c0984f9fa6764a34938468990be1a227cec85f11ee4ba27cdc68127613e6647d8614916f16d430548258046190c98c8325116e20941064f978f1615727b4c32524e648ec1c6496d80520a524a1c9c5128605dc4b6481f9dfe15a440f88be9ecf198c420d2730c6e48ca0a0c021024221040a04f65809a4d927b1c15107f2178421b4f61804618dc34688f723e6217c227820b097609c49884f5f856603ba485c02308a208342a093a489df198c48544e989d216bc2774f478e123c8c99e80131ecd3c96337804505464ce2791c66f008a1c249a98226917b1b6c3ad48998cc2124423888bd2502226447a93aa9e4319ec11d4f1f824a4ee496c4f1d8ad23e9a78dd3c319412336466846e9dff010c9c2400380063bfa78cc39908793c5e20a843e9e2b21ec1e04ef7861e0d32775c31725553ac6135862c935f04c400a48f38ad61e5a344c8f70d11230e2aa846a89070a944ca40038006120c1248fda8e5b189c36f44839fb23ac401f8483090e1984238928111ea000c12280770c2a23cc9f7872d135e230a75cc6bb010a09ba75bc7bd0c213ac67588fd69d6b4f7c7cf4507994212fc2834eb3a3c61a22758d1ff00053ab620c84429d571e2c2ab4e898b6a1562621c55702d126be2b389d6916712f493c45079166141a486c42107c1239e59381751885233690f88be916347543da4833878e079240dc0412715180620b8440823f22c445640d78cf21212001c4830d56120c7ec80d7023e000a06dc5d70ab1000e2438f1f20d241e49e5909d093e425415080fd007a096403c807710363e84001866d21561efc85687330c02142446688310e12036c11181e906b205d493d400381fa00f499d930d251e21ac00191f3263e42a441987bb215520ce1b2839f135d206e0328079121a3c7c834907904b24c340f485a1873e069a08fc0d704b2120c7ec8833090e168408f8f151e2e3c7402086630e62185447a92812709047e01d811f20c23f84833411f823e41dc473929d1d124a0447a87bf103618522d0c487093e3aac78a8f1b0082198c31a927123624e5c47c8f23243e1eec3df8f211e4a150c2d04eab9f9e00ec331811f20ea18d493891b1272e23e4840921f0f7641fc2a187bf2106168630085a102f2166a419c0d7090620cc7ec4e89807a428c8eb908092174e0c398937a91871cc4840907f0f6e420a419c25900ca01e42438e8911863c5478b8f1d0e6220cc30a48c3a7ce230c83090a720cd230e01e8663023e41dc94e890b11864a0483e88f50c2a1a3c994870f0c5e18d483d90750d664e1a744c06500f201c4243849f1d12) (ReplayFast.packedGroup 6 0x16ec1ed83d1058a17042be8d251ad635d46bf8d850ace0aa45ef45858b7605bc2e0858507a20f6c15d8d351c0637747088e17055215b45ef4d898cee1c1a6afc755023614924bdc97b013a268a6acc3db079207240e780c3018e00bc1494d238cd21c6c685c4971e35340e2f881f099ef381c72a90711bd133ce8cd8432995722942174ca190f6229a4aec983013a2732443d4d313291b8e843888705b9152600b8d9119ee03e40238d28802f005c03894bc802f07340e79395002e15244808d991b2215243718cf7097600746c48277216621844178cfb12b925e601186431b7e42ca4aed4c91a511b8e2a4801707920f6ca5e80290522257437189011b220f4467b8daf12f20b0415e8d23049223c465549798052362413b94c51a5203e4152897892bb005c2a494bd00523644322895d0e7e3284655cda519ee36248408dae9943005c32286210a92005c480848111e12576a5e854900d21492480c64f005612a465548f1920236622a4cca1297623c468585c50b66139c6c883db039a0f240e78247047e0a4468180151fb2387c1e481c907ae009c0348d5f069a15241928a83012a25ea478c5c50b663284a5d84e71b220f6c0e683c903920f5c0e78cf701fe0924123823f05220054013806900e201b41a6895d11e2125c6798d5912aa24e409b897a91e338d46e7827711e136fe8f5844e8d13421c31b86889a07342c13b8fd899e7371c6814ca1994233cc8f04cff893e4272679c069297932861ed8dd31b42364400b83d1057633cc67f94d3268a36fc6a0908710ca22d4a5d8ca1299d35066a082a11bd936fe6df82a11a594d16359934499ff36846c88cf301fe0f441ed82bb299525e6034897899e70f441ed82bb1b42364467f8cf301fa0a84a65c1cd039e2654a63c069002925764e0895d013a25faa5dc1cd039e00ac00a4dc784ee371a9cac02900294a9e32286b30e761b824cdc2910dc9263e4c7898712fa0b344dd498785920b444c3498f92f2266c16b898ea4ef49dc04f521b872a0d426adc70b044d1b1601986c49a470f6c1e881cf039603d490d93009a43011448d4d1b8e7a19dc9534d17806a4bc2689c6b32529343e3278caa9a0f197c3474cf584320a42655c4d708cd2e1e3cc94c70ee92606388868a802f005c6c848f181fe12fc4c040179b5252f41e483db052e17142d985c111e2005c13d802b004e13b42ac8cf500d62e1ca6b8cab1c62532c07f8980995712b42518e35195638b25c3c27b09862e1c4c0854501f203fc69194c91abd33d62e085b30056009c2ac85c509da005c13d8d0709862e1c2a28cf52662356a683c02b1b3132ae31e87270cc2124c6554cfb80fe03e404f4cf58b8a16cc224848b09da2de2655c68925a924066ce848d1b491526034898101fe368200bc0170b8a16cc0158029004e13b46818d1319f633d44808d0f0a9232aca658cf51a0616cc2e085590a8a2e1a655ccf51a0616cc2e084ad0e8a48ac68387c31a421564394848b0a8a32aa2a4ccf519f6340c1e485b307ae170468d83550abe1522480d24d10ca22d49ca45498a920cac5a948f187b60f44a5d82c1053a52f41e48297039e072ca6a80171a2e1c5c478802b0052340c6898cfb0c760b74105888790be221a478c71704f60b74443890110be23c496a94d7805600a46e34d178b8a16cc68b827b005613b471d84c300d22602a6ac0f701d952eea5d8cf6a98b073c0e594c4a97716cc2e294bd005613b41e483db052e374c6d787170d5e344c0e781cb297618f496a88611206222447886c929965354a628d36a9ab0a9407c82dca97700ac0e781cb1b8e130c5a182a500d203ac6964dd3805252f2689cdd32976344a6e9c27704f6374aa69d4d3054a0a846f954d38b8a16ec2d985c11a6253461518d48a99f378c1508d36a99b101421954cba996130425e8d02a997342c2618e30a99304448f054c78f861fbaa62c11101d5530e344924ca9834934a5fc85f11ee1a2aa5ec1cd039e0052a5dc27919f552e604e81d88daf1b4436b862ca96f193c3268556a96b17ec3d4819f0afd1ae63ee86b90b8d52ce2ef808b0106171c1e581e4a963173c9e04f9782c23e5aa57c197033a005241fc5e90faa070c2e7883ea31b14cc2ac46c58696524a360c6c50d824632a56c41f0bf6067c0fe4c8b8bce17a464554ab8b9e5262a54c41f031607e2a53c5fb031a07eaa52c5fb031a07f2a51c41f033607e2a50c5cf2932527e8f88602a93b1a5c23b84aea93702ec0f342878b7a16dc2bf4283850e0ee4141549987de024c0ec46e38e7e1b8a8c6d18d0d19525e35a84b8a83b0f1c1e1822d28395256315878ea927195410f54918d521f42a47c42505871e842fc87ee857f0b0c1e782bea91b054c9af545f87f2517aa45c22b06f55226402947f8dfa51faa33c7b328cd521e0a98558a90b08aca41d3bf057952062fa880128ff10943f8547d8bb646aaa3dc0b503c14dd61809374a7470ebc9d154798a7604c2a3bc80b26194e8e18093a2a3bb105c8ee5475901a4ce2a39c41707ea51c61d9880d088151461d99450a8df0b9c21e546d858e4d3aa27c417289d07ce2f884130f2a07caa35c3f1074a1102a34c6ed28c9519e0c98378a8cb104c2f887e2a8c717d43065461882e0bb421e545f82a2077aa2ec1290ede14faa2dc3f1088124b649687e483e7)))) (q (q (ReplayFast.packedGroup 6 0x52a89d1ad062618b2a65c5dd08aa532c2ab55118bc2079a3d8c15929711eb63d887acaa1f08b407482bea71717841fc938b11ba10dc46d86e92a1b052400a4829905222a2137c4b3096a09baa84c4372a120792a85ceb107c1542601680c4aa0f079421b802d259954168e283b6a4d349a474a8fff01f63c0aa81c31307c1540606881f083d705fc0f55487a90e0d52a75c3f729d553fe10d8294a9fb33cc64654fb83fa468c02780eea9f3466c21754f7806211aa9d0c5fd084e373c0fe91a30f42013c9d054f5802606a2a79c8f710be0822a78c52720894ebe9d784aea9df11542724d899b9e362406454ed84320a52a75c293066f0cdc1f054e98bfa109c3f954e782be079aa72c7010c59538e19b82988f5b1eb431651ed8bbe47b2a70c26720d1537e4558432a9bb17bc0f854db90923522a6cc6ff20d1535e37e82e50eb153560b781c0a9a70fe49c554cf82fe17bc0f754cb8b7a1392a64c1590ab953160af94b89aff0bdc6bf54bd85d650743ac54b988aa1572a59c62d287208e41bb548787aa0a62a33c33b053150e63ce87a70c5950b61fc8436a8570fdc172821b04c60a4aa0ec6f70df618b28d2c40f23493e7e3318f9ea4b31f5492c5415839252ca7cec6431f39418e330906289df125c277411f8932047a9dac49927694ade24692b68dd3002c37451cb8f16472aa01c411287138c62ef8e309c170b947054b878cba2e1a4c3c2cf130d4fb62109466a7a714cca4353c18be24f4a99dc3ed27814c6617e93ec9ebf0fdca0a47d782263d7a010c0212631071e01e933a8247071c09147678fae1d9a9a6c2df26994fce1f7929ea0c317c48304f1b881a3c6a836c02320d9429e02290a6a75b0ba4a0e509980424262858c049216149e61fd9278a717177c9c553ab88324d5246ec1c911b9236e0e588daa73b0fd40f144df8ca2137a461c65311854e5e25593f2a5c700dc97144478836111c9ce87eea6f7104c8cc892726f54e5620c94a4a6f717c483081ef0f2205bc2bf534d884a1c0411791d8a55b173427c8602a53f1754a5c527d8baa4e4ca5c52578bee183290dd22f06860a428f6c43703ca020c90351e182ba079a8e5c30f02be486a830c4130fc13f3e11592dc9e3717b49bd4e558bea10843f74e498bb2144c30446c18d861b0271dc5d3293138d62f89199124e07bc1b087e09a9317546a44e3182be1e2c2ad4e2d87f650aa70bce0b0c5a1f6c18991ac9c2302cca2f4e0b845e1bec8ec4d3585fa34d2703c17522f5380e3d183789bff1bf46fdc7ff019137ce0f88857020d37b61fc81e29bd317bc0bb81ee9bc70b6448f4ddda4ae1f826e9c41d23d9373e2fe84270fdd370e2d585b51b7f1e2ca1644c98992180a6d4c2bd0582020ca014d7f87ee0eac10793ab282935d63d087cc9adb00d42a694309ad717840f24d49812a07626a0c4250dfa1fb269ec79f269934de21385fd01921fbc37c934c9a6b02cc1fd820f075646fc1ea805d00d20d340a492a49a5b109c8e544df805e0a3c10f44d189a2137c2e34d258c9a344a67bd1f310be242a461c03511852e1e31893ac94a312ac9b749c58046190c2284999809204940dc81a8928707340e78dbe92771acc33c870291e30024240488786ba4e5a2d9c04f0359161631a8499123511d623a8d4900ba52f223acd49297a01946d483db0b760f442e08585002e1524026804b008e012415d857d08ea16cc4788e0b1c0635b44438569138923c62c280170a920f4402583db008e0aec2d98475009a16ec2e080490afa36a40e58d41110e23c4030894291e335ac1508d24910f23c4480849b19ed16ce02685bb0b8201242be8991133201842c8893a88eb161400b8da9170e16cc1e8804b07b6011c15d804d1c0637746f484748b67005c02383d100960f6c15d8549110d16166a48da9039216ec2e081cf1afe030469e834304e22944a5e8039009a012c02380490afa000c69688f10ce219cc2d985851ae934b60e781c9018209c495684bb1b5234f46968d311a6d29466d48d490686294469a94bc9a63190c6984d359a924ab46d481cf0392030436a82711a7a385c6bf8039009a012c02388f11bda16cc6964a519a9236a40e781c9018209c41a18d7f0b760f441eb85c10492095c9b68d3500722e1c023804900c216cc2be83751c0635b45288dfa9a93002401280169a7b07240e7828f018134de7168de3279634da698c0231b9d34b66e18dff0046374a67bcd3d1c0d171633780450e124a7c11345b38b6636a40e481cf01820a3c67b45b38b8a16ec2d985c11be638ec72a8e4920c2352267bd4d307b60f4415e89951a5a38446cc885d0e1241c467b80fd1a61384671880fd1a6d34b67ec80fd1a5935fe08b8d7e9b33008c321820a9a6b005c01294bc88eb380c0228e110396011c0248d351b3235b4154887115f22304030847502ee287270fc0250029385e0e481cf01821b6c0614ded87b60f4493e4de98cce19bc6f94b878c8a1acc39d86710c5a1c0c2dd83d107ae17045c34dd39b5207240e780c3018212ec138828f1b86190c6e7c44f23d6082a6e3c6431f9d36fe01780149b5f4a0477f4da5853a089a687c635089d127624e8d0e9b3319a48388227055234d269ecde9054234f26c8c395075a069a6c2c193038129460da8569146229441ae848f1bd135fe26e92ac9aeb) (ReplayFast.packedGroup 6 0x1f42b36c211017a0a52b35c02501851c163108704a39f10648e7566985e610641f992b4accf0c541bc564fac9e228a41dc83b076d59961cf8376acab595412c566381920acc753554b85ce0afa365c4210d9510fe20a8397087d512e1e283789e2b0c941908f1504fd0efe1f583bea53f512caa5929eacbf466ca67548384563aa23f2c4130be20b9c20b822b072e597ca4188590fea24c421f83c5078e0ddc3f282bcacc30c043095483883a08ac17383972cbe2164498906128ca1e443759482acbf0e5c17384130be2340c0f780cb02de5976b2e8dd2a7df0c049f7565d87aa3f3ab2dc7ff2b49596618a8fceacaf14dc29a831aa10b0f8415bc2b72109227e20486ed0bda227a1dfc847109a225c43d83beacab00a4a4942ab84420aaa1dfc3bf063e09fa95ec40d0f2a4af478d565385ce1112b28c23705754aae3c192aaac9f4664681564da332249c91b83d5242d54c62879530ac97510c2de8ceeac931e1c3c194e4ac8f1e1c3e9564587da174c09e81d6ac87100421952178826485ab20c02702c5533e20594ceac7f060c18d54298ce61ed21b3c17f0bde0d9ca1481eeac7b0bbc20b843e865f10bc8dc832eac77223442a5639808e03bab1bc41705c210fab1ac7870c591e06251857c8efb136480646198f0218643be563387ce0a02a72c6ff29c958c60048164ac5f0d44019834eac5b0b0415e8051255158ae0078009018958a62f8841303dd38d62098e349a07104c681562788c2058490156258bba13b42de855eac4710cc8cd959ca8df0fc420b946e8c9709a405491a88c8f192c3238352ac431bac06582beac3f14cca21c4552405066e0cd9442ac3b1934370561b82b6087610e8352ac33537c3f153cfa8ca104c2f893ceac2f011c95456158ca21b82b09c22f057d584618787890f0a52ca9a0c7dd2681583e299960d8bba11542ab560b8c4e1b82b04c19b032a0052b03c5dd23410d8e20685f120c20d8c0f755038fb6540a017c02d005e0d4aac3c02d2b0d48d62ee9234ac0b109caa25603801203ba842c0892109526e2f083f92935580629d85c6aa1b0f9c21a48dda9a60fe40e485e11ec62374374950d2859568620f95a0abff1e2c96848a18f16177c45052378be2104c8cc8927246d515e2109456abfb0d3432a83509143057c8d0487d84b2012c11d426f84de0f82080c857020121de01381648b4f0a1443b887d0b4e228426355fb880e10d2afcd54b050957de02781a2abeb096c13f55f38bf60802af8c41b100651aaaf7c6a70fa50ab620886ed055957b620c91a2abd717742725181a30224c2af4c6a90ec1579e37c87ec8da31bd436855e58b7e16c42ac554f814e0a2caa78014abc74714219551784c6545aaf0d0410a86407aaedc5d32bb5577e9678009255d57762e983e92bb704e40eb55d9831e510aaebc3f70432568aadac3f7043256d2aeac4190881574e33d8704aafb1e440b7957c83ab02540ea55d18b6e029c04655218a721e6c3c29520aaf7104c2f8957b28c9465e2099196ab9f0c3c1ba55cd83fa013c8d155cb87ee056c05c81deab9316d40fe55c79fce3c0c1549004ab8b1b7c95c55c38092068aae0c02500f556fe00580ea8a7f14fc2e355bd90b224c483055bb8bde104c78d817f2af55406207950086770cec1f055b9861e1e8c1bb55b7809206a2adac0250521465e13182bb23b2032c37591971a0556ce20c843caa7f17f4a9f55b1882e0bcc8c955afa8520da2ad6c4870d1d56ae12c95a980964b12790c04b1e41569e0138352aa031bb4a809197a32e5192ad2c7a31b9d50ae36c942aab4702e414855a18f52067c1bc559f82ea0d9aa73c5df29cd56762f88c8cab2f0c3cab1889d0fb6565aacdc401070e10caaccc6cf03513a062fe84271d011b3e188812506991b2e3d987f28c2f1b3c30b86caab2f0c3c44e841d0fba52caacac18d03811b463689068ab271e2c0ac8352ab2319dc3da47e58f221bac3f2558f811e083c17b8294ab1b1e2410b8352ab171b6c14a4d3781921bd469b5589aa6e3522ac3c215069910e604a8438ab0b0fa46a455838b5a15f26adc0411ab5560635587d2a9bf537c499557f832211e42c0557da0c255ee8cb81eea46f418491b81eeaaf341fcabbc5ad0b7a13b2abac84905aa55baab9c6a90eb155c60ac83112ab155be4528434aadb1bf40645217a8ca485c681556b9b7236f444e55698986443aa19c5ab2865559e2e491aaaacb1f7413383e0aac70fdc10d8789069d54062f89500905320a408355618d4e1f3a9ddc1892775544605f9510aabf1ffc789555d84361e241a9555b8ffe3d32aacc183283d555e29992f4aaab103c0f85553839a0c448d6552781d2549aaa8c21902aa0d4aa4dc15b2935553e0258258aa9b034420794dcaa9721ec42655498a1e22f2aa3c219255d55168d1808329f5550e1fb86d904360a62aa0c5fd234d54fe1f091a32a7b0224a7d553b8292056c00a55398b56079aa9bd1c5086954d62ee94eeaa67466c21a553188aa13a2968c3f925a154be8cd81f0aa5b52bc0fe5213896a53ea740d21300a23a029aec62126b94e866e787a3274154ae22b93aeaa530f541e3834eaa4f039c00a5525828a0052a91c30f2a3d54861898774aa3f08ac1bb551d8d561f3aa8dc3130f0a496aa8cc20f06a54e7e3d0939eaa2f0b7c14955158622)) (q (ReplayFast.packedGroup 6 0x155cbc0c5b50c195dfe852848b213557be2eb91a0a90f0fdc1079486a9c70fdc1ea94e2a96f0ecc40595eea6f352dc36f87dd26f15df699d93431bd1593eb2783b6aef70b5ca865405861e0e4ca025779884617f4753977783fa060ca935775884a1fb2bb9c699095d59662e7895eabab0fb40eb55b9872a56e20eac5d503a955661da9580a98b1e2ca6246e983921ba25bac3e916e907ae20581ea873b0e74b2c54d987ea5752a58c1472ab149f613594d8a3970fe48e5507d8bae495a29ec3ed29610c6618c853c87930f6c23a86bf07920a5a434c04510d13d1e0278f469e3f008c83e4c5d809e3c7a51fc3ef24f90d561fc953b2a2a0d5251cca3f18ba165451c4a3f8b32164c51f4baf881a2ebabb2c3e92ec959e60e69678aee31ea42bd576f87a6171a654c58f0b3216546544bbd880e100c2008bbcaedb41e41a6576b87de07625bac3ef16e95da6bb48caf0b0e32b2bb4c58d0b26337aac9c3ad2b255d9e9f98b5aaecb578c0ec4a93828a2a4abb1c5e90bd6179c59a57618ca611aabafc4051bd155560689554aebb003c00480c090a32144301575b8d0218b2baccc810b0e3222babcb330b0e2cbabaacb5b2b762dbaba9c5eb108e21248cc88e303e203f430154f78062119a35ec4e129ed09b613686bcaea317a42d1574f87d2168aba6c05703f55d2e9b981fa95ef2bdc4984ddd9bba180aba4c3cd07860d3aba3c013001a0312ba2c4c31d355d0e0948164aa8f0fdc1499547052d5d062039258ae7f00bc95752a187e24a82b9ec08907c15cee2e78abcae7356ec4f554e787f2539ab9bc55509cd4fee29b93faae6b14dc0d65733aa7610dab98c5e90c055cbe1f481d8ae5b41fc27449cb93a613cc4e54fa1805e4b32549c53b1f412a065498a87059e2a02549c2d505962a4ab95c6810dad5ca613c82771dbd5c9e334926eae4b172c640572387ce2bca63dd723147e163c63d57238b2a161c520571fae3e29a4b90c58f19bd5c7e2ca971d8b0e29b2b8dc59519c926fe4c5899f059226fa29fc31107b20c4c29f571987f25454a9d8350ae2f259c4a993f312dd29de04a8a76ae2b17ac41581ec816302c400a53fb86224feab89c14d0abd3e861888fa0ae23101421a570f8f1a0d3ab86c5cf0b9a2b12b85c5cd13a15c26a74842726e607f2b83c5cf0b962b52b82c3c30fe555a6ab49124aa4b00b4a92570390924fcab80c64f08c553de32794f69e0b0fa41f38a8e94f33c1480880fb1d2d26be0df81bd135d214642881ee8683025c0498a78866f0d0419b490d8fb20c3c48656ff8082221a4b5c1b903f925a64b4896aab9f013c02895ceadfb025454356fb8b9a2c82b7cc5cd18d55bde1fc81c92deb54541f056f3854a0a847f94af79192180a4b5cae715ee0b2c4b54d6b816a35aa571c4fb171525a64b48ae3059e259a4b4c2c905aa25a2b78c5eb080a5bbe301885103e15bb6041802501895bae67981f09797140427d8bcaadd317342e58cbeadcf0f9c4c456e590520edaa7ac00f29e9169e12d85a6a4f3177c93c56358f0658d2b71d3f3238a543294fc09d0d864a7ab1dc30b07da04dcace963b06595abe3bb96aea92b525436f56b386165acab70c18f046e0deab6fc15303cd21562058854a7a7177c9e943a38bbe07921cbc39707460c6aadfc0472b7e01ea9dfc39f04564efc6e956dd809e0692b6dd2e3043e194427255f786da0f822d9c0eb0b65568e07595f6a5970adc965558d87565632108c2112b450f0612d83c0adb302e40a781dead9f109cad282c303514d86243936086db0db4b6756d7804a4abab01c00b2c055b560de81fcada7002c00480ec81d7004c00880eaada3194c3c756cf82561dc21adc35b07815b36b3193fe86cf0c2c2058366ad9719343c756bd8bc2053cb5e5659830a5962218c4311e355b263c59404913f096c44f552d82fe4af2a2dc3a328b53c562fd952c877f070c1df8f1503b554461fd9510a3c3177c1fd80b923c1505e20c9416ad8f03446f956c587e64f52b61c5fb2639593620e964cad8308e41bd433187ca0cc2b5fc8a32a195af605d81e0ad770c547e756b983160702b5bc79b0a7215eaacfc79b0f4a5102941c67d2505484e2db9212911f13dc084485590aa223cacf56b590a65ace12d83eb10393ab61fa8eacab3f0c2c1c2959ead631884328887c9f9f0e7c7e756af82660cc2abec00b002605a2191c41d0456104c2f88fcf2afa0dda140c879103a0c8c14056ada3a64ddab55c3f508325aa61d88440aa0b0e24a82933aad170844b4556a7870653e2b52c6eb2d015a8e1098290ad43084c14a56918bba13b4b4884eaad3f1c64800569d84260962b4dc2910d66194436f5699a00640143889000acaf595c1f056978026004407756958f424c72b49c7a30fe55a4622a8528a7cf0fcc17993e6a6a310249a8568f8f664c72b46c02d02c55a2e05e8290ad131dcc29d831aad0f1fd49c356238826588ab42c31706ed5a0e16f822b083a465ab40c2df045610748ec5619880e5862496c4a300f514f629e877486d310344968368acff3a5c80880ff1ff14ede3e893b70fa559f62ac855b0f0e119ab3dc529208959e63ed831907c159de009800d018559d600980c2a42f46644939216a56b105c1f982df256956261f49588865f0c2c1c1832eace70e24af1933aace3084c3c7566f8f52) (q (ReplayFast.packedGroup 6 0x8946bb82a301ae3602621c0411f524c5c11390711c4e38ac14e8ee4931b08fc6c640d5847e092c1278ee71ade127447b91f301aa196c3318c4281ab08fc125824f1dce35bc38487db0fb2263406a822906b220c4699867d1a9715e43da4d33a5021c24838822906b2089c14e87db0fb234cc3da8677253a392a699c7dd0fb2158c2398dfc9063093c6cb8ee70e124a8c6db40d5931a08fc773928101aa11c46f340d5847e093c6f0898d04963b9c6b7849d11f2487c47b91f3106200a41e983d91a960ddc621862101aa354c9cd8de5093e160c2a091cd0ac606dc2cf40d58cf237d402489990372483ca57847703d201f403d80f701ba34cc15280d4988708fc01487dd0fb616c42df8d070c5a379432a82171bee42646a981b9024a310a6a5c7dd0b860f7c2dc85b10cfa4dcc9418d070946194432a8de51bd637c42268df6931b263492a8d4a9bfb3b947254d4b847e352a4c6c23f131a352e6cf80451b19263611f824f131a352c6c64ddf849e09443ee87db0cf2511c3164d4b9b2e0d7c6db4c378092044425180f100f652948e6498d87b20f4c11f824f06ee092c7738d6f0e121f741ee87d9186e0aec4c68dfd27060a8c6ef8d4a9bfb1f743ec8d33054a377c6fa498d844a2ec469984a300ee37ac07e898c986f08fc7738709186e08946c64c37847e092c1278ee71ade1f743ec829d186e37e41518e6b1bbf19e43864c37847e363411f824b049e3b9c6b782a3053a0f641e983770092245461b807900ee1f743ed87d901de53d42b184770f2e18b438687630caa39a261bc23f049e0f641e98377186d35be38483d307b2377c6fe8663103635bc7e388f723e6383c1bb8e1906be4a8c99e8e051c2a380424f8c369c2b0004014939b244a4c7c6aa85411c2a0d2c0dc92d29c1f1c246fe8fc711ee47cc40d8d6f25021f742e183df0b7216c494e8e050cfa4dcc9418d070946194432a8e011c12383c2268e149dcf093c125823f04a223d47738e0d1bbe37f47e3cfc71c32198c9fc8e150fba4254700861526524c6c70786771202384c38d8e089f8f198c30a868f265218d47078e011a0e240470488d50e36381433c8e129dcf094411f824f11ea12746d34ee58cee1c32683c7dd0fb6195c316444d8c72150c25e844c92930a7438649199bde388c3ee83dd0b861f6c1ef85b907a616c41ec8657093e4a0c3168e6306ee19e41af82bd1cbe0a8c5d8449d80521f743ed8d071292195c316865b0cf2246430a924f0e62399424e8e5692931f743ed8ee50c5a196c33c8949249e38f2772c6510caa3b943318df11bee1c9c8de4ee592324fe47334d079dce341c7e38ee520ba4254717505d8efe18543ee87d90e1e1c0c33b88d51c813f1e70e877f1c353ef633086631bcd3b966f3877f1bc9341e3ee87db0cae18b432d86771a0e24646f8861512021cc46f54d079a0e246430a87311dca235479cce471202390a772d0531202396a683ce2b1a0e18c430a87311dc93b9e773924f1c953b9e330924f123239943bf8e3d12024fdc72b4ee59c4a24047104ebd8cde071c385c70b1b313aee02286729cf700a412c4cfb84f2082a489d7810ab5244698a938291e300f4150867291d300fc9c448b584f22dea449c6532bdd2246a7a94fa90cb1feca1f484390160e9cb1e47c193d21b0c4e8477f8c6a123497446c987ea077a339c6632521190637692588c3b145c36d875c8c3710142f585a288a717dc20c81fc88130fdc8d695650e0d00163de800504923fda002c7bd081240ac3de87b92f321aa42048487091600149b9913522ca094412a863f0a865dfcbce8023064e41ac42e886310ca1c2448988b50efe114c30d84bb038e3ce430cc1110a49001600282510c3100163de87b92f3210243e0800509164594bc891708c331ef4bcc84090916150c30e977f1f8e0c9c30c461d890e19cc9b64005890e13c489a8251049242bc9b985630c3a12548a7909b222e3ef4448835d008206d4421800520c9187624a90c8881310243de861d208918660da86188c3b1ef4528848f207118661ae838b1122186438488e88c33224c44889110e125e52204c6a50ce610242bac7db0fba18b2204c61920f6102412a804d002d1026243861908121864243867311e110262ba86a50f7219cc234846709aa132c2a684088aeb15d49e14619a0f61aa424397990d4a1f043dc87bd049200ac128825512024e5c23482950976150430c8ee71db63aec7628ee51d7a0c9c320866f04f2082442e886110c61c244818913214e071c3bf8e7b0c3a04443648445130e0b4c4be461984a21ef430c801b1fc918663528487005611a43de87b92f3233ec82e85410c3133ee12887bd1fc920be0e38cfb105e21b289ad79722aa125489a579da1f2122c876579788da123cbcb579b808e01ea204d1a108f90f0620483c0af331ef43e0901aa53719bc94d5797a282122c8aa5117a22e453c84d8fbd219206d41ae832707155e563bf861b1f515e4e01185430c330c9c30c906aa3d7008c8f54f7386563dcabc8c04d24555e3ea9b917caf1b176499c4af795ee50fabc5c5bd0b5e155abc4c5f328255e1e2da8608992f325c4e384f3139d325e28084fb192d37762f48ddcaf0b17742ab49c189fe14144e057839fb245c41939128ac630044b1851eba3d6114a94cc5d72f05186694c8618af07) (ReplayFast.packedGroup 6 0x2f7c3768ccc979b36045e657d781aa375c13c8e64afab159c99257d385462d1abe8c1172b815dfe07c86e2aea7035412c5651804e01240dc807aaadf10141f485cf03b22124ba9956eab9f0e24bbf55878a66155a9ccc2db0a0a168a42dc2970526020c42d5307883a098c187889d2aa6073c1e49587002a573cb284c8587aa0f1c1a646e384ee1b8a058c0a5016131ee0569398948702840b1494398f6290a328c6511a25005e4a1801698fb00349834a4398fa32142c58a42af9f0b54a8657cd84c64a3a993c3e52f9921968cc892722f64c9c43257cd871210cabe5c395246d4a3e211928eaf931ea4bad57c78bf64172be2c5f50fd53d661f48f58ade7032cb7946418fee1902be1c2f3239d5ef63fb97bcaf830b84148438f882a0e3abdfc5e928055ef62088640a3bb0fcc8ee56f3ade6571abddc0b305215ece28e97b2a54317a4950438f871e419abdcc2e72f2d51be1d3946e9bd3104c6f457b790161a9c3e857b588361fb2bd9c6a70ebd552e115954aaf630fd478c57af84fa09dc87e57ad90163ab2704c0d51fb209e4704579d87ba5e72941d2830dbd39864058e60ae831fecba057ab8fea4c2abd4d4f92ebd448e891910f091a446278bc3f11e2d34c613c8d30af4f18d40118eb2a0bb039482e57a5897e12f474f57a3880a5deabd0c6df2a2d5e7e2018434ae8b407cba2903caf3b0354149529f87de4a7abccd02d0ad23e22bcbc3f508795e5603a8520a36f10141f491b6af230394753578185b6041abbfd75f23365332badc39f29155b1e2e783e90c354a4694880c8992f106cb6349c1992e13e44e056c790065142a23c425288d58f6b8188e2aba716ac2af55b9884e0b0a48fc5cf123d5466207977ca9e7103cb6354c9883e062c833547b8f165322842c31b210951369a19644a88f1bf4160543b8bc202d40f34f17871e3c5a9e6c3f127994fe621394a4a7ef1784a3d4e03861e108470151c5a38a075a9e6c30f071e0d429e1c41928b14e261d59518a6531d2c064532782de1e442c04545a05615147ae5303884256e2950c4fb0c054a762f48864a5231ef4a7451e985c247a2941d1870dc148963c787d2a11f17cc2be50778832423a75fd0f320ee09f475f51bd874a4a828b8c3b500f545962168ffca29f40342168ffaa26b17dc88bc5db0c19432613c8d98a1371edc06450998c620e0ca798918a117108ca5250658b5610da428c5eb0816214282ec4232345409e13b8ebc9f8f0c3c1fb943a9f470b947d1484387e2210a7d4c42303f93e7e17a820f0529110e1f884429eb3101c2194ee78d5612ba772c4c12045398e35986b7058139861fa944c92f312fc4bc4bb58c762ed2717ce2f1f0e15ac81b4e2f8ad2159c7c945439c5e3d3c2a18f589c5f151c2a2902699f718f467d4e2787420702711ce232076124c8164e238936123c81747058d661c1436f4e218046114270cc67f0f9d35c677f8d709c2b127c9204e13872a490a707c60b1021383672585671cd5252e70285671c31113622691f31295380625e8cb8929723dc4a54d738fba1f6433c8d72986f484461b4dfda79a4c7a6fbc7dd07ba0f4c3ec870301e619ec15d4bb5803a2ed240fc1b5103d377e1ac8563133136be3a587dd0fb20ac4ae94d81994e1bb46514d7981fa265261bc7dd0fb219e461b8d738e961c0a6b7c7dd0fb65d6a6a5c7310e36384a699c34b09bd349e3ed87d90cfe0dcc3da4d078cf2391261bc7dd07ba0f4c3ec8679213a0aec386410d821a4b3247cd08b11f12ed6261844e93034fe46d788f4923318c44c042238e22185a06ac23f0496093c06a84870446246461b927b17692ede01e8f9e976b0f641e98375090e00a41ee87db0b721f642df857d0caa1ed432b84670cee0af462184931c0a379c6bb8e4b06ba1c74151849b17722ed472185130b1a2eda621c4931c3930de48c822301aa093c11f8251186e3ef42438655092641fc70e8de71aee393c2b593031aba15543e74c379232035424385b90b7e15fc920498d8932126c71949498936368a48cc91901aa088c24c8d9a92330f74125823f1232341c33c80d5090e00a432b84670b06093c9b9822304a20f2c24d898d120241d414b8948931b0f741e982bd07b20ddc72d8e091bd6388472b835f0e3a0a8c5dc88bd1293490c10f491981aa20c411148d58f4a15ea418c4931b3d195624984991c5d12764808e66844709446d340d584a2035424e82231c89127606a82511dce1c2411f8def0496383494087d9008a429c99e929b20e20a741ac88310ac64c9c72f422381aa09447738709049e388c11f8def0496383424e8d7b0fb61f6432a8d43054200f40e382232546196c1ac8d4b1cc51956128823f0496093c06a8e0d12323b9c3848e231bde12746bd80290fba0f742e183df0b720f4c2d888d5057a397c61b86690546089432a835f2506398a32ace5f1c6e38342d885bf0ca2195472e8e610aae150c38b875b17d1235692a8dde893b1f743ec80411f520d74838865b0446252472f40d59dce1c24127824b047e1f741e987d907b235bc24e88f723e603541ba898d0cc64e0c62187db0b721f642df8d711a4e011c46a8d871a6635dc2be80450f6a41c433b8d809a671f742e183df0b7216c433e92831a0e194432a8d731afa360c2268d7909464c0246ac5b90b7e1e441af88d50afe))))) (q (q (q (ReplayFast.packedGroup 6 0x151e45a844d1b7a03542e185b90b621f642df8899103237146e086630a8e0ca43188d6906ba010440d93b5110e1c246e4849b092623d47ec8dcb0d1630dc4808dd70e2237522a3c0d51b8a37042a38d69036a0d74982454781aa37641ec83cb069e1a142e185b90b621f642df86310ab635442a38c0d09261f3c9b98dca9033113445a86851b7a16e42d887d9103218c419487cf26e620c2318c027037218c2418c8b5089a36f440c80d507b20f2c1a78c1101aa0f641e5834f07ba16e42d887d90b7e195424d84930056390c7268631120206e4723855b0d26357426c85471a120a649704819889a22d4418804d0d0a20643e74831889a22d44188d9f1b2e36344848d6696f7124c5bcce4d064e38724d7cc1716ae1b0c61548b59b4e1f6c3ee88b492530e1cb11432981aa24a46e28dd906523542494d287064e0cac6ab48b58d364daa31dc0d51bb60c946b24631809201ec08d830305fe383a226c929048e26bc22697db1b7a18c445a8bcf186e18ea45acc3701aa1f143df8899179e2e0c5bc8d1f1bf222d46ed4b79986e2e0c44c80d50cbe1a2c47b8b7b10be2de46e04b838e3a1c9c7328499120238f25bdc65f009a226461b88f711ea217c3849383262e2e0c6fb8b7b19f2421c1058d19000241c267cc0d51bae3764357876311dd2e0e1ee82c70796035414887dd0e9a24045c186e11fa618849808d2e979f01341da97d0970712646824b7b81aa35f46ea81bd210e5f4468a4631935e091c163844d1b7a18c45bd87c5113219547de80d5005624042498dcd1bce391c393868b11ee23d442f8709210e4e0c6848d3b022e13649664b7b93361952318c9af048e11346de8fbd01aa16e41e985bf0f8a1efc44c857b0c6223dc47a885f0e124a045bd8df91bb6393c9c190a7267a421c77f8d4d053a0d6468f8d87022255142d94b7b81aa18c447b88f510be1c245bd8dcd1bce421c9c193171a1234ec6bb8117004a011c0de807a96f74a0406a8567266e4a6c01c83b51b825f445bcd0871a012d1632f939a889b11344d74b418c6e2ba6154803d0ce526be1298d9492535f6c6d3489981aa18dc3198dd88c63425c347865f1bf11136bed8dbd0fba0b1c226899b0c62193c1a186e10e1e1cf444c82471252344424d8d0c92530b1c1ee83d3057a035449489af1fb2126c6e849af9b1a09dc1518b489253035472f8dd71bea18dc45ad0870cc652fa44cd7db089a18c41a18dbd0fba0b1c4cd864f0dc21cf431dc0d51b1636c46d3908119f118c6226892919fa18ec12386308c7700ac2dc83d32daa01ec8d182c71336042c6fb8b7a8c6324a4bed844d0c620b1c4cd83dd07a61f6431d829d057a0aec37580cb213a22641638e0904f239747238df10c6e1cc475d489997064f3c574463bafb611343188cfd125200ac163899b0c7622d45a289af11320a849e58b4104f2391a44cc0fd1bde379c398803f113126be16387d909022f3c33c875b135e2f346fa463b8b8616c431d84eb1bee2de46d68da3098233e245ac8b51a8933f649497db089a18c4025804700ba34ac5a280fd13852d167288e531bd618dc39388f092535f6c22682c713360f741e98929009601340238cfd0576017469f82a1168a35e47044d3f9a7e350a494d7db1252113269fcd3f092234ea67ecdef1bce12446f549299252388a349c5b10b7e1a4a494c631058e266c1ee83d3048e24a47288e5d1bde09e43958bcf213a1d6c72f82bd2fa52f3e7288e5d0e5609e46f782c707ba0f4c6a182bb05422d1c998875a9253091c494849b1bd524a6123802b058e266c1ee83d312520aec99889af858e1d6c4d78be30b8616e42d885bf054253424d7c2c7135d24a616383dd07a642743ad82bd0c7624a44d7cd4b0e4e394a31dc5b907a6042c31d49298b8616c42758df717122d1c1518e651cae130468c4631858e266c06a8fd91ba2126c2df85c301aa16e42d88dd119fa372c6ea86311fb224a416383dd07a6091c6e088f11a5e42744d7875b2fae0af41518bce99fb03547ec84911baa18c483188f5250223a46978047135e37dc0858083048e3c8c6e049af808e03546ea8fd90b8616c44d784eb19fa13045bc4e099c12394a6fbc0d51bee5f646ea4df784f209dc68a499b81aa0f741e5829106865e72226d7db1b4e11341638dbd01aa1f749678fd91c66008c4cd8e570cba1c746fb898d2f4e12ec373864d1bfa39626fbc0d51fb238cc0118271249a217c47b898d26f9266e39e8df701aa0f742e183cb0b62266a967ce371b35266e273899a9bef4b3c6fb89af804a0f642df810b010626bc03d52cf808e37da71bc497194934e606a8d8a9a0f020c01690a88c7701ecb6a92ce889b5f6c6de80d5089a18ec3e286588c7738dc4c68e3701aa372471c82790c7a38cc39885b10b8613941ee82c707960a4c3ee87db16f22dfc260875b1a0a4a549888de511e234e2226c5b10b86139416397db1b7a0354bee863b2fc21964bef8d070e4e11347ec8e0900465302226cd0701aa125ca61844d1bb1341e06a83dd058e0f2c14987dd0fb637447288279097a1cac5bc8b8909121d6c683862cafbf1f743ed97deafc31f146de54c38e4e18ec011827929855f767298e5d092e1f1472e80d50fba1f6c32c8e672fba5f7e32d862cafbb03546ea80231bf95f6e3e38dbcafb309ec67e4ccd99a2) (ReplayFast.packedGroup 6 0x37661c895229baf14546c54dd58bea52226e8c8091c913736424853c9ac3358474f8d5d9aba3a4c13c8e949b970b242174dc987d2578caee4dc59a065884a324dc18be618226d8c2a9054a42ea521c5e90fc5074e04981d286c336c41b08a431f5d0d861b28361216936c686f83611f6936be4938897053e1f8a6d3c80b2615367e2f595549b37143ca774d978a364bb26c6c3b12b01362e2ec94069b0f05bc95e4d83900256e26bec39f2a3935e62eb86089aef14343044d719e3a3ad2655c1930ac1207640e8caa9adf0fb4b394d698bf25a526b2c50d278d358e24085809ac335747ee82772005357613e827b1fa10dd61e1837486cf0e0c1b34d578dfa1fca6aad5271d4d354e4e18d518a0213fc4ed4d4d812e025454847c18f8226226a5ca630a0a251a6a2ca6309f22952689c2c11a260aea6a1c505165134fea9382c08187003c00480c29a771ea49df4cf399e607ba697d47b245e564a693c30f07260d4268fc40305925b8a68ec405059e54ccaaa4d1988464d525dcc4070806315cbc88bb89a2f173427d861a9a23108c07281f89a1b049421b4d098f3e1c04bba4d0588462d52680c8010519310e1fa85db23ae310c21b4cfda34657348f64cf987625ee267bc53b032e15fa3d7c01300225c623d5c7af0f5618b2621c4531a0e4eaa61bc0932bf252aa609c3e9012655d4bb54c118ff64c9a328c263057647243288290981f0eb40e04bfb87d247147ac4b838ab6345c2ab4b7b82de2de68cc917a8fd717e43f54b558bee4d5485481fc851b176ca31428985120a341f04915a0d61d8c42e89150f2d2d062fa80f286c30d841ae90be94873ed41af8faa933701bc0318014931b1ea40c985808b6716cc0fb8551096a03ba04fc27b013d25268d188d587860792466c3f128c122d63138395061e18a431094b291331e8c72a4779807a41c23a7c05308fd116622c80bb09cd1a4e2f993bc8d1f17cc29988d48c1f176428a860e8c7f18fc6cc820d0ef21b02043c6b5010e12e231dc4810c4e12e2318c48108fe189c2bb857109a2119cb80800b097215422a3c5f90f421faa24ec04d276111361ca923e865300ac232403f8a8e4844318849d0a8e22d4342844d01aa1f742e187db0b7216c42df863b1b9619843478693063a1d3c33f862d263618bc19492e9006a23d49408eff08e635a401c803f24920dcc09281b91a5e549c907474f8b7e170c06a85b90b62372c3478dc50fb61f3c32990790f1e35442a081b7119a167a349c5470c7616fc2e180d50b7216c46e5868f089a22d4318849d0d0a0f2c1ec86930f2215ec607976d0f9d1a4e2a3863b0b7e170c06a85b90b62372c34788b5093a1f743ed8ddb0cfe18b431793248d1f03542b185670ad2376c6938d688c77113445a85470c62127406a87dd0fb60f2c2dc87d907b216fc31b86930ca641e4316834d0cb619fc347857b11ee217c31d8c13181e0834119801f17f61e546b2463b916a18dc2268547093a1f6c3ee86310d26194c31690790cfe18ecbea8e1d064a357231dc63b1c551a4e45a844d0a8e18c434287dd0fb61a4c3278e190c591a4e22688b50c6e151c24e86850d2638947238e670cc24ba419388f711ea217c94087cf041a3bfc0008d7d08e6158c693469381aa0f641e5844d069e22d431b85470c6212743498b7906521984974803511ee23d442f928125aa3bfc6cb83271a3a360c02a812503720054521807a8d2703541ec83cb089a0d3c24e8c108c6312742a388b5089a36f43498d391b3618c470e86610c6e4ba49cd88f711ea355c3a492811ae118c66cf8825215618dc3ed86611f3a4ba418e88f711ea47cc9408e211dfe15043a78d630f6e1e3c122864d0c611d3e6b38749824a06e40138cf68d2748442a346319ac235546b2865f298512762a388b50c6236f422688b5093a151a32ac65d2462246224ec49d0eee03541ec83cb069e18cc249849b242237345bd8e431202391c32a8e4b0cba246447b885f041209e41228e048cab03546e68daf0e8e38144cd82790e4e2d5224ec49d188638a424c8d6f0ca6386a24ec493093612643a48693093a1d3c6b78f390ca91d3e329864d1c71127672c849d1c7d1d2624c849b09261d246b7874f0ca6396461b8e688e9f263461b8e3c8e931f743ed86551c9a392c32992948d27124c06a865d242219547268dcd20f2357448c923124e518c690886548a8f16c42e18dbd0a8e22643ab874f05ee0c0c3a4844d116a25243188b4109d62e0c3498cf8970700ac67c4b41879616c4012843725bd18c62dc85b10fb218c45c147499b7a22d42a3889912921d2438780d51b1636346d88b411a5525263ab894899f336346a793c51b352e0e6b38d8d1b2e4ccc6d64899916a1a142269752910f22ac418c3832c85151e45a8685089a03542a38258903349ec2be4547916a11346de85b90b621f642a38d390c6e20c431887b7110e37e46f08d530cbe49cc0db939b10c6217c7b48de5243e23dc215802b0ca61a3c4088469092617fc2a08de710321672443cd970b621f642dc88310c6234e46a786630c6e49cc0db83252736218c42f889511ee0e2c84b835f0936124c3db8e4f1cb639044808c3720a6246473548319b1a34e46cb8d670c6e16e42df835d0082206c9da888710d6124c42f92730f6e15fc6cd90792482357240cc5632399)) (q (ReplayFast.packedGroup 6 0x410c44c932320c5027e00c8fe304123fd416e904b1eb6007c1a190530e4e33ec42f88f705ba412c04f835d8c6e1984345434380323f8c16e904b0c6e193c1a18ea301f201fc13b820b097600ac233409fa42240da00cc0cb05ba412c7ad8657013e0064751823f1fea0a849c188710e12230447a835d206e226482184a920e9027e11f865701960b748258ff505424e0c43588710e1220b446088f506ba40dc44c904309522404917907520a612ec75180f900fe027a1aec2dd20963fd43318657058e36d46db849d009a127c33c9057057e1c74127835d0d16246431990530c62416a1aed0191fea3d6c7c9837b03620d740e08a1885bb0b741288fe285bb0b74250c2491fe90b761048255201108a6331863704124024023810f05ba40dc248822900f2094c80c890910823e4c7ad812510d108a60158209201201ec12990190cc624244208228889306e47ad42dd80560824804810f008e198c31b849f00f6094c80c849b10825bfc114cf5b03723e4a104c209206e08a48148a5120961124821873105ba3c4467f90570546128407b810b0dc63a8a250c2292052082481b82dd1e2233fc82b844920862944825802b0936420216ec209206e08a48148a51209611248218731093e0a849c1977f01fa21b4751888906860b7413c90528893082481b82292052294482586630c6e394c82b871d089224447884449841240dc114902914a200ac24f804d058e080c110811122e20962114c2291e2212848218111089112861148f11041240dc2509057213a121c252897920963a8c33187311ec112861148f11041240dc3348721094225e4751802502163d8482584a5216912861049037009a121c24b9229209511261148f110046082481b84a11ca6412c82b8449249a217c47b849926f91126138827904ee414c75184dd2dd908a61049037009a00f411480fd2086394c82b922b0b0a412a114c023041240dc0268229208613bc9b2904a845308a4751803d0542032c2248209206e013416382210946394cbe8811720ae0afc838899110d6217c67d8d9920a609c426e8993018e112c4cb93d3248108a601e8643041240dc13b90b301f201fc42e820b0e1212fc8389043044f394c82b42098412089c2459028844f082411388250451089e10482270453123c82142278b8a4e5c25d8209090e19bc02282c70406240483d90531d46357496a801b105e2174788870920e2089c82b829d0e8a03c407985291002373a104c5c50cde011416382030412410c41284ad045240a4480907b20a60a547518d5d25aa25fc42e870920e2089c82b82d30e8a2dfa114c5c508da42ac11482572031171682586170b8a421c348885c8c2f124c82545c5a096124c7518637106a10b63848fd527063c42104c66f27963c44104904b0c6e418c34488f51faa3a8a104d3cb1e2210b475180251faa042c42e88af1e3e40a4255834320a6095c31e8cfb04f2406400f82091eb60c9c83c905a885b3c9482b866f008a25e413b9029272e12ac25d85c5085a217443087091206089c14e93450c2e414a216c01b058e33ec839905320b61cec3e18257085917163378689209619c4387872b0e66414c82f86b30f86171482d885d20e51a263988688904b19bc08b81111d463c4413b801b038e20bc75e886b097640a442f9397249a412a114c8250cde01143a4886b117608a46ef929aa16b4dbc855804900f6095c0dc8825203142ae81b82571f26242480c4825904a3d6a840c04d058e080c1108a51093e412c03d8637123609640de80411f251de6125823f051e40247fa93110ef23c42835d28125353f4e31a82530496091480c8fe31fea5bfc41290951f261e767ad874911ed10b680c900920be11142168c5e862f1e7418b83789f7b1a94b234fab8f9a00143e94f698a264b6a79cc50d2bd523560fd81f90b562352791c00d001206a278ec1cd286e0f22780c7fb148d3aee37c8f4c9cbf17e472f4eb58ffe556c1d087a30dea1be4b1a87cc9d2b0fa445188a5233221248bd81b303ad3a4e20e83d5062e344a735d7af1d810cbe1f2832e9c970e547254d9b8bba366a144c0d5051111662f0845899f3105c67c4e6987ca573a5e7c4a3179d399e1f893c28c3b0bf430e4e5f83265a3a48cc65d123139762f591a49c330bf470c4dc18bae370272dc7f72f7d32ae1d08caa99ef17ec67b4e5987e658da6abc4251aad1ebe00687ae9c07175cac348e9872a380a44cc49111d1134e4008898810f134c0434e5787965e7272ac6d529c1394e25193a685030fac14043bf87de0efa728c0b92a9d385ea158e169c9f3d8c9c54e4d883a52ca44fc3eb113d0cbe200832e9c971074b08453f87f25cca1ebc3d70a7d39261c2963a9c8f1914b584e43872a565a720c5fd2e110cde06a83369c7f0eb4b644e3d86024fd271cc3a12cdd34de3ff8d369c6717e43d587ee9c570c5c3ba4e2982a65442712c4052f9d388620d880305853876aa2948c9c3714dc2ac4e19816e562a707c42507c138261fd97ba9c0b340c15294648417006c93b820a9bf35bccae38f0f05463c026fbc5d52ec937d620296a7299d37c61f484050bd65b1c21a80fb2a5d37be1f4978e9bcf101c6f34deb87da35226f3c7fb2ea1231e36188c6887310e4ac24de58e7e1d4415f46418a0a19026f0c2990ea20a426edc8010585) (q (ReplayFast.packedGroup 6 0x4cfa2d9c1590b3f366c2de94428aef06cc0db8fae8aab0f946f3454b8f4253a2297c5db25f113beba4896b06a5138e1fc8d6a894332348cd9176855b096c156449d87ca37d2237c3d10b761fc2227d7a51d311126ba297a51dc910b62f98dd086df1044320436b924e46642f881ef285e41821aec2132a2d0d0eb1a822885bb4814907428f9986352457042298bbe481c8d042098ebe1acc3b041f590124ce206cc0e901ce0054b0496ba813f1aa41758e7a80a30dbc1b583e0803f00ec03f80d880330b7482580192052126400f4021a0ca07f200fc2dd2096006481480211fea425400f80512086128c81b82dd209600847fa8663013e402400c902911ea0d74216801d1d4501460289053013e40240108ff504123f8c01482dd2096198c00c90290e62342c1a184ef1d4640dc788810b0106137c147804d26224b7c271853e80a30b7482580211fea198c04f9009003e006481486350e4e1a3447888f711ea3c448f98047176a3a8c7ea810b010640dc2519043116600049a986728043027c804801f05ba412c00c90290042198481b84a3208607d482984bd1a6201420fac2dd2096027c804801f0042198481b84a320861cc432e9057003240a4359861511ee47cc42f823f1fc6008c8368d99263e12ec138905b0c9a1b9a010c09f2012006481482dd209618d411480210e3a1cc482b90431ca60d742374021803240a416e904b045218d4346835d2086342c7518eb311ee47cc42f84bb003e37f4010905b1eb607d47f180791b3209c4012890b00ee5d1a1aec01920520b74825863511ee47cc228854111ea4a0400f84a3206e37f40108eff20b63d6c7c981b90e9204944338fe284530064814802300a1027e16e904b00323f4c814401f85ba412c04f90370cc2007c7fa8019205208fc1238fe3203208a43bf88410f3908a67c9804305ba412c00c92b72051027e00f809e844f0c54a3c401f84523f8c00c902905ba412c1259009003e3c4431a93830e1223d484b401f803e414c16e904b003240a431a82291fc6092c8048227206e348482b834320861cfc088852509761374751801d1a1e47cc47b909486870b748258663003240a431a90630e6223d4685842d1d45089e1148fe30496402411383431e21089e00c902905ba412c31a84ef007a410c48d8226868701341148fe3003e414c125900900520b748258663003240a431a909d20ae246c38e937d0002010447b88f51d663e4c8f9870909761de47518d0b20860444010844900f5007e1148fe305ba412c3318019205218d400f868d11ee23d48f98709176a3a8c125824f201240649c1881b1e223e4c68388ad1eb5007e1148fe305ba412c393801e84530b74825834311ee08a21a1c0192052008c16e904b23e6217c687924d097609c41a1835d0dca414a1aec34305ba412c00c90290c6a008c42f820d249a47cc4e28d0f0412402433188b30d82130c361863f208614bc1868767023620f408489c686870b7482580192052008c42f924d0c6a08348f989c51a1e082480486630686414c45986c1098618fc821852f061a1d9c08d883d021227221a1c70f0412402416e904b0cc6006481486350e821d4482b90431a462ba47518f611e2108a600c90290c6a425a0fac0192052113c01084bd097e3d6c8298d331d4500de02781f52b45006600c904b09420064825825504a240241048fe280330d747f180370952410c2438343206e198400c849d11ea4a0477f88991f263c441148ff5048a341c80486891d4512761ae8fe30c6e00dc243834308df4ba481b435d806e00641ae905b0aaa230c362834b230e01e40b3435d806e121c1a190370cc20d744c08f9286bb0d7411f8ff486bb00dc00c812503720d7482d86330092121c1a18869206d0d762aa88668687294424f80372095014611f8fe2806f00dc1c08685003241e43e74037a03200dc1278fe2806f406401b82471fe900de80c820904a6402200cc0371fc6014400c900905ba412c7ad824504a63fd47b39018813f48447fa40518032402416e904b1eb6124c24d903720862404729905320ae094c80c865524e500de00c801f8496402200cc2dd209600dc81b86610032158c249801f0952410c398846f11823e6200fc037206e0b7482584930032158c00f8fe31eb641fc2a0824f203206dc2cf823f11a641ac7fa4019806e40dc00f8fe300323c4416e904b0926014425490430e62093c11f90191fea242404f41f581de07d4b9e409f8c2a3e4c47a8077047e01e47a38ff480a300dc81b82dd2096124c330801f1fc6195c00c8f111eb636d46db907f245e15042ee80510ab6093c80c81b7103e3e4c11f8ff5008a243c82b809f25c61f441a18a53008e01cc2d9818b01e10d0e3c1854109260a748e89649283a429c408886f0bfe205a04fd24320fd014600f8fe320fe0b742a592b0806f007c7f1865700323c4416e904b1eb636d46db8cff093e160c82b80372086126c92085410ac6093c80c81b72442493a01bc6570b06127c9178047006e0444265824f00f649040e085770a6615449b8401f80323c4416e8f5b003e08247fa904b013e217c47b834320a61c9c028835d206d01460288f9a868708247fa86371202410c83190370d02127204fd087249a33ec751827120a61384988401985ba412c00c8fe30c6e027c24f84a9206e) (ReplayFast.packedGroup 6 0x28ea923c4fb18c921fe8c38c0f10fe491c58b8b21167a13ec2e692a111d622ac583840724b21bac1f289c707065a04586524989f62c72923cb17164213ec2e68afd059e2cf46f383e5160d36fe29985dd1b7d48fe31680f31ca948c60268580a4431bf49cf520d830e00528f8cb3d238b1fdc59c51bd830e050c0e04c0fab96303a8c7d2a507c1303e0a88a9328be029c00a8191181d3e4e4f587f713d13c7e53a87f714e1396e9ca85fb083207f40cb9077083257341fd80ef2a8a002c1d186c89ca3396c53141dd87f6177c33981dd086d36a6053808d0b5e19ca66ec0a70a7d232e8df8e51231d21fe83994a7031a17ec1da9595008e050c03c8015010619cc2d6857d24f615fa415c5eb1056367a422c0f11e151be6008800902d1195669e86f90ca92086535859519b91deea0e875c8d8b50741758da88c3f3e4c15d4363aa62366c2cf975d1065081e1f486c4827f0f9420384351146249c83091992c522294445813f0ef6081c197432d8172005209fc92728ca19943c9817b065a187c09f8822865b0fac49394650cca46643c98e3506c605ec1968205840a081c41041818302211400344c78a6e3c7a142c3e70a0a173404b86c3237a4ab42d284c7119622ac43f8284a37b0f9c47188eb10f222ac142c285077a5dea142c0970d860a123b7c76f27213e9e1ca8fa6910f0f9444347eda69a1bf421286a90ffe535c3f68799288146961d79374a3431074a2951978cfe1ed28c6c6f50eb11d261da86a90fa21d243e987692ce256aa8b8cfbd1a79437e211826307f641cc0108bb52a4e4eecae891a28043060c0a18020a17f202ca2850bb87da076285ac625279142ce2ec86050a1a242a855c0892cae171a853c3f32f85425e4069256a12b055c0e05081976a16d40a193e2a0f7062c3d1975aa0e70fecb6c507185de503a836c2e1237920864108874a0d71bf421282e504c658b47d14b278bd62c9a832c2f72d392f7e5ef8b26a0c74d0ca55505f8fb6491a59ac407080a2cd2469c5db11a5416ea7184088dc70fec3715057a7520692829c3f1289d3af61f98ebc88931124ba24c23826e04e46114d3f8846072c36d83f704c60b94a158fa32a06395c05e941d2aa634fa5efc0d117bd215e68188570205412e257867d275d410e844926125d540dea93864aa0530b5434850198d52490a804c40718253fd617797ac9fc7202c17d84429fab0e1ca7e4df1aade37c407c80ff2de13f4e4059386900f106c4019458851b201c1464fbb88465ddc68c46e38bb6475c21b802d083e1b8c04193548e931aa43a487d090ab21546464fb9875a55727cdc40705a2462ca014f999012495a7c9c12b1ec13d9e16884030b453d8602a81a89eb750741604f4781e23c4a792c4130faa07148cc892706c6225a191c30f07220c8a11cc263083a22748cb95031cae08e4a204f1f8296510a788d63d25593bfe1e79236871f214c49590612c521e440b7838e9dcb20349ea4ebd85f63ace405843e9c3f19f470f4ea38a7218b21b0c3591d020d82735c16f1ad1390632984629c671e2cb074e2b8d3e1d8270fc48524aa014c6964e058f961a74715862c9beb0eb43c58ddf8d521f4a6dbc7a50f3618b26dac2692c1135de65891a29a6714cc2fe857e9a0f06346b4484188062102682c4190bf6341483b418f831e02a20eec1dd02ba342c68391ed00a62092698c5fb295e0802691c78b0f612dfe2da853702ae1eaea9391a28e0f5dec5bf88a281771eac71987eb084a19e438340a9815202ec00a4d2183c60f0ca5248718bbe0674a57920710e125e64bc857a9a1f020c0238e1e80b72a4ca2f805b18f5342e2fd85330bbe07240fd91a3129252bc1e993809a0b341c0fe4cff831a05446074cfd8a76065c0a493e499f71be42a348d591aa32c607093b8981b078cb5e948d078a02a4a5893bb002a0f0c02381f8976b108ca9381f896ff08ac1b54ae994a2107c2ef81f9234606542db8c7b0e762892528c0e12945293e4b58ea6944b481c9af496b81c225aa50cc3f5083233f24f9c80b1ccd271e3fd8432938b05bca2549938a2a4aca4c8c80d222d2606259862c92f33a9c84e8e4092d7037490393f6923717cc98e4911a40a00542308558921f15ac830490b807e171a484c47d08fe1884004846691e7119c7014805900a0a32478c67d2601234e1fd9185014e10dc05c8d04918714949e348bba5ee15f43d29300916700ac026807a915f200406448ad87d20e249c9933a91330b6cac44889870e3722438c45d231921b618795a090d70c3c1c993ec90d304cc047964a90cf146c9874841859e562241ec5d91aed20d62ec920c906712d4902482d900e1832412c5fb2825207e5f180d116512076a938200902f101c3ea825b07ce20723ced199124e38123bfc4cb0aa648f23bcc6b30ea347c46f5474985ee083cad54741883a521239dcc7b10660232227d7291cd51126224844e8e6700b4b3a81648dcf0b7c6e946e38bee58240fe44d789ae5c02362d53703b11b0616785a28d671734950469187ce379a345c56b0ace3ee232bc65719691a26134808c874700540b18169014e0e8a339c3fb03c9195e3fb8cb08cab200cbda464190025f1231fc505294118c67dc85671f75185e30b863113e604f45274631826e04ec55d46179536289409c8c0c8c2b1d8c47945c58082)))) (q (q (ReplayFast.packedGroup 6 0x19ce6a886728e974fe43a587ef82ce1fba4fec78f0f9115566f3855507d22a6a4d9c4fb10552546b868ae11be22c8c4208afe899314cca5a89fd099226cc2cc894089935c345de89510bd2272451583e9152a35bc49f8945070613cc26489c6952b166449e4a2b8b3224d24a8c95112ca35bc4d449fd8a6652d44fe8c610b32291a4fecbbd2e1a27f42f48a2b0a02180c47188eb109222ac54a958507d2379c1678bda952b27ec6088aa294575c348d78a1b09f62f2c55b8a4b18120b3c4564a1b8bd2180c6f388e3059e212450d8a9526762ea24fecbbd157e28dc4fe843307d22b824fec8a51092166452e8a2b1bd627f291ecb1b1be22af2773d585164113960c692f71f4a1f3c29c96d109c9383e015917e993714cc40889798f4225e2631c1cd2c012f4e3d08810957f318c5e98c9b10822afa6d4c7a126a529a696680ab00291fbe7a9861783ba185a3a5c5010ce7141465941dd8b261664534419387f607743a581930bbe47840a981e7014e30546b4433f93b60ce627c89cc83771f641318e0e83271d2c0ee81bb032632ac118833e837707743a587ef06721ffc3d083fb2afe1a9c19f87d1030e06ec33947ef8e96303c3a581dd0f424fe42fc87d907f6072419c957f067e061c196918720e64a9460a8da901e2109492986ff0fde0acc36f91c886730ce499f4b458f1e1f3a3a5c1dd0e962d12754c62d0d3a1e243e44b4586724cf23f7c6210c4a188c18d9274867307741fd83390bbe47846b4874b02a6305405381e68e9735a43d085f90a6615ec02b85df114247841fd873f02960e8a39fc3fb086d11e62f596ee86ff149c98b904486730fec19c837f032211e2339c32d03bd15160688bdc86ff0dfc0ee4479830e0cb40dc81de867f1e842fc8fa50afe14ec99b433983ba1e842fc83fb067e0ce41bf965103be10dc05c85ad0af6015c03d437f8f4217e47d2857f0b0219cc29d804d06590ce68c381dd0f4217e41fd873f067210dc2d6857b093e1e8400c84790d560dfa23cc4fb262e32dc3ff854486ff407c7a98b4520750ce62fc87a108f2049419c923d06fe012490743398bf21e8423c81250fb20fec0e48ee700ae068c21084a506710dfe1ca837e8e7f17e43d0918707f617fc29387ff0d4e1fac3f787d10e961cfc1e7824f052511e62bf84791d510cfe0ee87a10bf253a419f9353180206749989332a6a72bec2c0433f83ba0fec99a8c0103be077499a819d07f607243d08cf7084e1f643558339804e4a940b4833907c20cfc3e75333a66615ea57dd4e9213a34b2486c2db059e2bea3d9cd9f177d0dfe21087b307f60724ae5890d20ce09940d08199002908f614a8297047a0dfa634c50509f631a29a6c3ab0f9d26364c69211195538d620388e111d638d49a1c8ab138d4cfe4f18593139121b61ca886c83bb07744ee533d929e33762ca89e288f316047d2847919ba19ca99bc32d0ce53e962d68fa4a66716b4339532587aa519a991c21b2a52550a36ec6dd0daa18b2966d2cd00294c7e2038c10a63712d49034d6d8a52139c6b684eaa62f141427d8cb8a6171edc3df8350a60b1f241a287d08677035419d520d880e2ebe2088bae9803029c9064a37980228dc1c18a2aa5d3140427d8c9a8d471a64351862c903b108c40e52e38a7215fa600c38707123002970c6210f1d4b6e2e58cc88d731ae472a52cf8a6658d46db845f2f094b3695291a8992b140427d8c94a57b17a435986030a0a32e2906c0b9295d46f62d7808c8423098c16f821088f7484484e91d8846b11ec11a86828eeb14e43ba421187f6084251dc26305be46fc03095d7147520c61f28830982b0644906432d814e0cb251dc0a70029287e2e68cc283bb336c8de81dd230e0fec50f8a3b0bbe534c95d91e1086e30541d152b18b9a32ea60ac4130bd6299460a804d10c9305645188e118221acc60a4a3b83ba46f450f8a3b230e5ba45328cbb09f64a84b7888e101a24664ace859517d60c8c6264a3ba30e28ea754c3fb0b5a14ec3398437017205a251dca65250e5ba420985eb0c0623ac4558c11183d287e8de81dd230e0fec51d85df29a64aec8f0843707465be49588a1f248e58a40b78d030196104c2f592590c061bac470892720c228f45df879102ea160461780591d514ac62f58a1f2aa928ee8de81dd230e28ec47091992c52367c5e38a4702ea5a0c619492d809a24b28ded1bd19b54a6e27d8cbca37b07748de8c76a50f13ec65d51bda30e303c65d918707f6078cb74841320e617ac27d92a12de2238447580cb10ca22ac60f83e508660e048de804d254a36a400a528189f6305a50fd19911c21acc63548cb89f6295243fc2f70eb1077643f8b2b19b631dc0ee83fb119602e4ae581df00664a048c383fb143e49ce13182df0521232e63b924d24e6232a940ca2924ef165461248cba30e077492694ad119649dc45488c90d6632da93bca6525022faa465d18724ee461c2ff84fb11962044a7848cba30e0774b7492a111d622ac92694ad0bf6299460f8cfd249e4a045dd9177058e083c1d586a911954a061679177188d49ce0ee9187143f5ba49398cb707ca101c27d92a11bce23ac16788ab264e287a939d27324ef165452a527387ca101c27d92a11bce23ac16788ab264e2882927c3cf2b9a4a92926c5fb0846468c0fe81972a4d28ee3598c670b2a) (q (ReplayFast.packedGroup 6 0x35a4b86816f10ca5c3498b8a7d2e2a034454c445d81f600141fb81930bf625e42648bb104c6108c172924d2346551c7cb845d243513262fd81cb0f1614ccb0793710bba5e1446f803f0a9a1ae42644bb1959a0fa45ec84e517c92c8e56092a1159d25e600280fb0bfe2c8c4bc881117c60dfa4bcc4230bf614cc3ec8ea72aa6549c4bc845d1f2d2c8e0c9800510da03ec2ff8b2310222f8c5d888ba97c700143c585ff2c1e19ccb3d48bbae1a286c57085e91176180a591c86d0bf6072c3c5853307ee1f646838d690f423a9c21394e90af619e401b9545268e4c94a434b1f9be22c7c47188491dcd2c7e2e78df1163e2c72587c40708022c3a58fd2a116592afe2008b088e8b2c7c55f8b2281f71d142e78df11656001407d8be304c60b94ada924c97ef100c5f34be381f61d141f4800510da2a6c5de8be3153621b45de8bf70db6173c45288492b1e5cba604c2cf17cd2fde1f48bd917c710d41678be497b32294424958519752afe2828a9585b6379a07dc0fb0e8a001455f886d19920fa42e78a9519ae141416d84351bce10046244a958b2a229c41c8a65152a2f2e2828cd697630fa42e78bb10bd2101c95e939911c6536c65c4bb1997a3364624840111312afe002842304c61f64753939f2aa60accada9526867b52bc99a40fb800a21b419e8bbd0e8a0fa407d8435156f0b6c33ac2cf17c503ee002833d156e17fc40895210e8a22944538849107245f409980f31caa03ec1d6818d1f7236dc31687d10cea160207dc5cf2e5e0fa455f8a6501f203ecaed8de719950cf60028ea7067a2ebe5d48cc8867b1e84a7484270fb2072c1fb818d1b521604abf867901de10249a38083264a521c19e92c0975316545324af7870e311255fc3e9157e14146a595db198d2afe1f48a652bb65e046634ab78e8a0fa4002886d156e2ef455f88e311d621244559585086a0b6c1678bd8957f00144368ab7177a1d142e78abf2b124af465e4abf85b60b3c5ec92a117ed2ade3a285ff03263a9c98b85272c065a5c95793f91d36059404a8f53196e04e452a4a958846098c54992652a4e032cada82c7020d22ee470892711762b7251cc8e12332367c53e4a3791c246642ff8a1b14f62b2c2938d9f05b63ffc16f8a969437141427d8ac291772b84bdf8a9890ff13ec5604005800a2772412c1332c3d00160028c7689cb0b3cbcf4005800a064c412887f159a307c27d850509e2139465d88bb19ad139666496451976335c42388490d4e2a6c36d8927114a336c94e88311eb21e4462383810712067c532828709c922ee36d85fb039614cca6584550bba1ae4a4e9634904b064c412887f959a173c432cdf11655209660f80050e8a173c41285e90ef2180c471884922fa59140998cc92c3e32ea412c5cf104a336c29994b51536341c43282db2a0a2992432cc4514c610046b7482599b6173c1f28a9b1992335c09e82db2f1e5414200840314ca311c83d8be48e8b064c5664005800a27720eec5cf1be100160ee87450bfe064c00282dd18ee1d2c2688cdb0bd2180c4709199124e20946cf886524222f941728dc4904b17a430188eb1156238c4248b1b14fa16648be8f59141604cc58383810706361458647ef8b9e2ad23a5c5cf1599134629985f90f4235a43ff87eb236a15ea16ec533007e14a48228da1102217e43d08d690af641bc02b903b266212049cf86cb207e1fcc310862701e20f3c785881f0e221c7481e8fff0dbe0a2c2ee91a909a20b749c74749891a40e23a2c193000a1d1455b970724791d1654a8c608c2f03445df40ab8afe15ec0c89330800b00fc0e585fb0e9602ac299800509e232542ee86db0d72185c2e384c9896a52bc23dc7452d8500160558533104a02ac3a587490a6617ec0e584c908460b948d1847b0af61fbc2ff852318c200147114749815614cc3a58749104b063497b927b10491d2629994b5153617ec0e581930992108c17291a308f615ecacf87490fdf177435c87448e9317fc291970d208a1efc3de90110eb628dc37597408993064c54d85330bf6072c01f84c90bba1b6c35c85c7096a53ec1e183cf0e8a5b0ca578461017a185c2ac80331bc11d163d292ce8c2f118405e84e88aab1d5c99444cf8bd22bda055c0ab03bb140465240ab83265c1c3a585ff0fde148c36d8a9b03ba22ec2678c6119261d140558e39175e4964375887e8157064cb83874b15361fbc2ff852303ba133c64985e90c06238449388bb0db61d5c26d853b143602ac05e80150c2e17a40c68baf0fc21e442c08053294d133e45d8a9b0aaa133c3a28e390e9122ee0c686db0bf6108c17292651176497c50d80bd10391d1634e8695000a1d1497b8e551d451d2617b8748899f1b6c2fd803f0eae136c2678a1a8c2f08c465544db831a17ec40c92f6899f133c05580bd09b6318c030801483bb1d2c2ff87ef0a46064c51c816703ba185c7ae41dd8db62a6c3ab81dd2cda493250dd579052907760ee9707196a46bc50d47ef98ee064c3f781930e962a6c2aa8ab78b2633222aac18d2e0e32d48d785e9080e1554ba08603058e0b3c37588e111d6249c45587e1138e1e442c0921119562adc21191d8956f2ec41c18ba895371ffcadc48bb831a17ec45d474b8ce617fc29485fb0e96326c8224a958b263202515c2cf17d11d2e33985ff0a52064c3a588112089) (ReplayFast.packedGroup 6 0x59e45344cb78d7e3562655c5ab2659326e1ea8131254932162d685ab0af930462fc86ca981f1c7481f4585a5760cb2020cfff1f123fb480f903b207e01042c24be3841e2f6e64291be976f14cc58f8a3700f52c8e132808c963f00ac0138558946f01240269412844f066411346c9a612030c36449c181a22f92486cb2d01a22f9a45dc013001a5a5c698404b809615fa00bc0170e5b001458f8b228caf17fc32b8cb28d9359d40d14683895e0e8e0159760809741bc2bd4017802e4ad40024033a0ee001200bc04b00f20014179804b07e600cc9ee800500e201941f982f307620e8c3558c0104b2083c109801701e25a5c2fd8419254a1b24486857e8067012c355800505e60ec4405803307e64f7403280710d0656a411f823b18021f3c31486210c4e571453486cf024a587c3c74683800a202c71080f3009617fc019807100ca0fcc17993dd0d560ec424387f504b2080c06a820f0426005c3968bb713822f6c2938e551b6e16043e7868302de58d4b838a37105622ea5edcfed1e1640fc7ff93d12075270624f84a313812ede2828d431a96307466c8acb1c923112396c3f30bf6106410081970d924a9484687ce8e0b188439645498b8224321d1c43d27ba1064ad1418787464b1a025c00507624744002804b0e0a0bcc1d883f32b6656fa025c549009601b40308a69030e2edc3de869b1ac52ede025806d0a92018453481870026001417983b110160fcc2ff93dd03823004902825920fe14a433989c1a076407c7f68fff176e3c2a1d1c0bd22ce1c748b540bd8e2e1c9c8b4404b8a92001417983f300961f0c3de869b04a2270405e83a293830a5414886dd07aa1dd2025c549000a0bcc1d8880b1c4217fc4e080bd00f6013402580490b0209643d2879b042648fa4e0c2f3101614a49344705a72a03c22a4c00505e6202c01983f30a921a9412887052dae211693182948e0b1524128869b0f7a001440589c10bfe14ac019970d05e61fd471083f317b64e54036806125721c1424088450b022be40b788ba97b714ac5ed4bd3aa5246fa2a4c005101627042ff852b00665c3417987f51c420fcc5f1939517a6032caef80eb0a9249ac8df8291052e5a8c11f87050dbe32ac315831b2aca0ffc23c8fff1fda40fc1518afc97a700141d882f30bfe202c4e0852b07e610f47ff903b27ba3c2c1e78c0f17a60a4a607d22f047e407c5db8fec980347f4962858097c7202c29582f32cd256fc5edd26917b3030cae04bd390fa391c3964bb18b9a296a17dca1d01a22812019c00500660bec4058b23888a21961d880048f671da49124033a30e1ecc3fa800500660e9ca6c95b11c4217fc98b852701e203cc81f90771e16207c3fb886517f11ece8c385ff0a4e4c5c01988a12dd20014ad88e2101e62c7c1d383f3181e4f7421e841901e221143d94b1f85e600123d9ca1d0f662be251cc5ad1f4a4f7c2bd4033a30e00ca51bcb3d25b62bf4bde8b2892f3417c36e4033800a33e401941a1846e06842b0490d8b7e5a241f040338066001471085ff262e149c07980f11e1640fc40f8be510cb034443248bb8bd6180c47091992c522f9a44cc5cd17b51ece2f5860311c246643d94845a62e211459482d321fe21963768b2c908b03444158f2d0b9a0b4c66047b3991a2eca364cdb70ee255921d1c07b009248c2019c00507e617ec20c939503fa573460081970d920e8c01987b304c65f023d9ce5b000b00144ee46a18d42419235cc3ed1569185e6328c031bd62aba1e8c6a9076a4192002c00518ed02ee20283d0800b001405d84c98ff6336a05dc00501761fd4264421bac6a086a264c5470dea0b0c1ff87a12b7233ec67685f928fe1324a908ea889932cac60f8c4710ca2f921e8c2cf113102ee00280bb137a1ff44f440bb800a02ec0c9c8bb0ffa1fec67840bb908a00143fa85f90f420b0c1e881930a66177435c857b121a02ea0c9c7a10bfe00143fa95b9108a461ca4789510992185c29487b303261d123d9cc81162e301c55a944d0f6525463fe8cd6921b1e1c35287c8908b001442293170bfe149c45d8617800a1fd4adc948f0c2d211600287fb0ffa336400287fd0bfe149c98b87f52b72523c40f88449177324c3fb8c8e913353e46cf4865859e367c1f296a68e931d24826484189f25ef23a2cc6f0b2a28f230bc0f108ba3c2a0c9d3f9152655fc07881928993141463a445d8c2e2c4a002c00518ed116e01584ae85bb17e4a3f419380da29a207dc3ab2031001600289dc80a314cc2bd80572639001607d8533000a064c3c5952108ba014416e942b05ca507422d86db2f0a39547d1862d09b21a543ad445b8f16086cb868b1f15990b7607d80050f16014416e86db1afd0b7607d800500a2064c22e970d05ba37c4590884115f90b763c5821b2e1a2c8c51c8a9884371e843ff87c90d4e1342028c5ff0326117407d800500a21324b86821b102236e472182dd07d237c43a28b0f1a9222644248b3b11c64a8216ed70d14362b8451b9730843717fc00280512a421e2c29985f91ad21e849cf857b262e149ca72805705ba368410d845b1c86564c907855c80a300143c5853307ee17fc6df960f26e2237c5f1803f029a2f4c40885f91ad215ec02b92a5002a483c0e780512605132622e81930992254498b970d11760fa46f8890d1bcd13260c9845d01f6))) (q (ReplayFast.packedGroup 6 0x1fae1cd97b68a4332dc3f5810d97ca043429085cd000a356c6ec882b1c4237d453a8cf1167a4a7c2fd8ae114325c6a6face21002e2e9a6eccd5b1c4227aa6adc0170b9a1f7c2f497bd13d220ac59c85fb1ab6173430188e510720b2c04b8df4821b2f9408680051c42336a152ca771d4904362e6841124b2148400289dd0d66202c00b8e47083217ec15283f5143257b47569603021a27cc0fe92d303bd0a960638dd91a9a0a941808ec49c934fcc4b14a77812e29da723c5cd10562caa6ecc8e51072238c4248dd91a9a04141658b929ab3180c2f48b2c8a4301dc29042a19ffe0a941504521800a17fc7108d591b4e1484079903f179a166450e4e3985fe4f7270bc415073610fc1e292369ab300147108da70b9a35646d8ca670b32329a6bfc0b3237d32de6d380048f1b1b64a7f42a185423ffa151cd7f1b623cb41518f26843b1e340b0821c85430a8465b4e098d862bca703c2ff232535662089259179a16646ac46978d2e1d7a6fecaf527e629fa6fac105019657b26ecc95f27e6260a6a6c095012e2a2a4b2cd4d12ca02744c54d7fa1fe43541508f3c929b13e427d894c9aa70f9c5c5490d921a277a4e5d2e91395133e3fd84ce968f1fd485949c7880e271a420c7f91f3519ce2e78e948cab2d1c07b8840817b1cac05e458587f6161210dccf304350d1e3398d52867f4c5c19f433b868e0cea166c6270ca90ab616682ac9a6b1ffc6fa4d0b88aa3ce20b6c19302d92c3e2028b0e99f7005c6674cf38ffe33ea403c3f1100d22ce24f88b28dcf098c3734ced883a376245ac41d116930de32e9098977310146794bad9cae53aa57fc2eb1c2d244e2eb891294f70fbc61b4a2187ee4c1a4cfc4991bf922660e48e4e9103100c203840515fd21162018407133d13ce2008bb8800b32ec00284f3194a32ec00284fb00ee27723f5c4f919ad1e761f48ac48d974a6c4ef45618b2a2faa002c00518ee1fec66d87fd0fea29942a38cd719f61bd410d8736867b0e241f28dca85571654663400597ca4ac463b840314ca0aac19e85610bd2133cbde86030f2223844759199124e22ac6b193270d9620ac3ce8c8d03de5b1c1db816f07021fac60f8d7f000a2b323f5cc45006e2e8c56e8c2b20ce083c17a8d0a8d9717a430188eb11564c9c59c8b030d96001457646cb8bd2180c47588ab11c62bb453d83f710923d64aee917d07020e1c0998b0d286a1e2c597456198ee100c53282ab067a158459685eb0c06238447188eb2332212445581ef1ac64c9c1dc8ae118422e54002cd35000915862018b3d0bd6180c47088e311d6466442488ab191a07bc6b183b915c2356c9938c2d07f200140598cf105a20edc62c8381061e083c17a956310890ee61f4917d03625332113c22718f50aae63b8e090bd6101415588990c0623844759199115607bc0b78a211c0e4c9c5dd88e917590aae65d8c771c1210142f585cd0c06238447591991156358c3d08a651c0e4c9c15587ff19f633b43f582c316be2ff437a83cd075612dc7af42ab8bd6173430188eb1156101499388e12332381c0f7816f0bf2311c36588e90dd6180c470888118560b447b3839f07720aac2b04e09867a2caa6f8c26504ce12e26f0c16f11d136862f596f90c0623848cc8a471b0b32346194cb7a07e3c847f64aa5aece2a9219ecc77067a1fec65b8cda9a170f3c7044cb79a160cf665d8c77067a32dc5f285cd1aff336c6bf8b92996f2f9419e8c771726358c4538a9b0a96209c66b86eb196d0cf663b833d000a49e45d747378b2a332219ec33d17ca299456684030b9a0fa46b78cdb183e17a44368603188e23ac1c39342867b0cf45f28b931a3e2b3219ecbe5000a0cf45328acd1536100c2e683e91ade361445288a71092209caee8c1f1536335c2a586eb0f422a6c21387d90bf6072c16887350e6e332435f86850a66490c2bd867920b536162018433086a0e1c1688c4510da30726b1c4031ac535fe1f382c91bcd358e164950c9ab72e44bde8b949ab3298cbde8a669a171fd4adc433d815e028c19e4cb78d8632da67ec5df0bf6342c056894890cb17ec67e8865015a028465888d5a95e07ea432c5fb19fa056c46a94af196221920adc3f902b6077a65bc2cd0e692dd64ed89950dda277a5a3cb6b05960b645e249878dda31d2432d1a3079e46f44a4485b8f8a595225bd5210f1218b2136c4b704d9210616d898705aa2d1a35ccf050d72492a396cb7503b113863df858080530964014807a89071efc2bf4017800a4ad400b446b88ea32dc1e440178e5a00144058016887b00ac23543978b9a2102019c771231d005e00b800505e60fcc1d8843d083203c200bc00505e60fcc9ee83970066001417983f3002e47f4123823f049210f41e782910526138426e84ae802f0014179801707e6120c20d88650879120e0798df913290e5e432800505e6005c1f9843d083617fc6a9852901e6265481f8f0b054a3ffa01bc9e912ea51a44f54033806603c4432800505e6005c1f985ff0a4e0cfc21e8f0b1ffe106c0798483207d00cea56800508320bcc1f9843d0066001420c85fb03960bcc00b83f30bfe07f4ae68197006e216c293833f2a8a368cb5183e124760e5a01bc5fb000a10640fe939500660f541f981cb07ba00da6a8d0870cba0a8c6ad4d49864e3dca6a1c2632d16098c46c822d29ca) (q (ReplayFast.packedGroup 6 0x89e90c8ba6821b04341138017000a17fc1dc823709f6488429386e5207a382459c43b9821a089c00b85cd0bd608dc27d860311c2466464683b9098a185c5c985cd0bd613ec30188eb115623944138e250d860b6439a86eb182230ba30bc5cd0bd613ec30188eb11562e447128c74898b488400243b99c42043211bc10d044e001411b9221067d08de0868227002e00142ff92210a4e0ee2086c10d044e08dc26284f909f625ca262c237021a2cf411389750b9a17a430188e510722ce4262809705b20422262c227002e2bb2141c4072ef508de0868227067e17ac0868227002e1734002860311c223ac8cc88ab050627ac11b89670bd632345b28e1716ed08de002801713d617342f582370c050a0e2f585cd0c0623848cc8c8d11d622ac493810d044e005c002962920c205bc3c88617050613144a997a32eb630ba262d75b16bd0a0e2e685eb0c0623848cc8d03019a249cb14817102e6418464688e5104e20e447188c510f2158c4b28097154a1b0c16c84c50e720a0c44788fd0046208a552c7e51d45259600b85cd0bd6180c4709199191a1f945af4953aeb63a8a30bc5ff044e0434293801707731b94155c7c1207908de27d88e1233217ac6468cd9189223944138839172a025c36182d9020a1cd406586eb2a95043611385cd0772185c1dc810d044e005c00288eb115625d47308b3d046e2c5c20397ce846f23ac4558ae705561ea411b43b9844e17342f583b90bd604341138017000a2384475919911563234730895309f625946d08b0f2f9e2d8a4b2c965174e259e7128c9292cb1ea46e24953a33227ac20989bd2dce271c21a8381058e593472342a5883a4a5a086c2270b9a043415286179ab213ec4ba443f92a602744b342a5821a089c00b80c7000a238c5778849162e5c5c40582a4821b089c2e685eb021a0ee650c8602821b00141138017021a238447588ab11c621241dc896513d6324cab78ae0877317ac8cc8c8d124e005c20990612c521e4421f8f050772533421a8381058e59344d882d5150910feb14816f0bd6323400b8aa5137a3e9c30b410d8bd623848cc8c8d0b9a0bbc421880b021a11141cd8aaa844f001411387f5291e089c21f8d8c8d2f1bec34b42ab91d622ac58683872e46590a113c227165508de59e931f19da2b92113cb79087e17ac113823717fa4ab46228c8d081646644518c75264e0aac4508c1c97fb08dc11385eb16f2001447088eb233222ac6468c4519461014bd1932716be17ac4709199191a098c05982e3237e2ff2651c237087e17ac6c288e0846f089c2f58237255a166403b8ca2846f08dc00288e12332385e70b917a9b8b3714b144237887e31da113cb79087e001463b82270b2a33242f584051142307c11b8c469bfb46642f58ea8844f1654113922119b5089e664840505e2228411388a3264e307a6e2c16f2eb508de1f28fd4844f10742ef9199124e485c6e283c704d208dc903822703cd2de65bc843f1bf9385e0b797c89bfb00143fa948f1b1b132463b4b79887e2de45954aefa442173447088e3124e21246fe929d0f2229f4aee93f31c2e03ec5774b7998ee14745664673872a288228ec3e90a3a19cca668847036a2de26c2d1991b0914768be83e90ce606dca66443f800a33e40028e211b1a14748f88e21087e195e57087f715b910fe17685eb082e1fd42218e21087e30b429e8599108e195c8cc8c8d18b21ea48f2443f8bd61fd422187f7185614f44239199191a58a421f8c548a3b2cac0028d8d0fea388428e8ae10bd6105c17684431c4230b429e88472332323462c87a907363acc1e2951e8a3b00146c687f51cb617ac20b82ed08862a8c74a8aab10aa16643c88abd0a3a1a9cbd982090f921becb1a859515a93a562cc87eb1579396e2f58005082e0bb46c687f50886173472d8e951bb2211c762d1991d5332346234e959fa6001272dcebd0f520e6c75983c506f205bcb1488531092376699d93f316ad3636710800505da3aa46c68b2d05da363453e85e916723a5495695b111c637345834d8d9c42363457085eb0b9a33c478892ad174e238cad88849267630b26c6c4171cb637641ea85eb15ba4ab447091991b1a32345554e5b8bd6105c7629199242e32341ea82631b1a396a762c5eb0b9a211c470933b27e64ab461595b117453aa65958e21000a3aa457088430bd63884616853d108e46646468c590b321fac65a4ea9800a2b3442184171d520f1c71e410d91c65c0c0864ea985da105c2e69217108e4cec60f4ea391c246646468c449d2b2ce47888af29cb72d8c7888c549c2f4cec9f98ae49bb317ac90b88e1255a2b2a6c6c39b246d043647088e323322124646933b16b2385c5a5400597ca0014710810c9ab71b0c56e410d9b1a32f46ad80171b1a04343fa80051bb23e4c72d8b3d174e3a54b558ae09d2b4a7c6784e5b9cba2e9a727d3f3174d363608687f71b1a376465c484f8386213ca4c4d8d821a00146ec8d5b002e10443fb87df0faa1fd45388f931746397412d91c50b3232cc1d891e51b1a53643d48add18aa070c9f983ef0b2a211c44b8ce106161e2c6154e4792ea56744d84df581a22caa6ecc0052cc204326adc0052f56043265bc7912f6d271620887d52d651fae3d487ea821b043465d443f873610fc3d489c48a431bacbd9410d8a42043450cc4fb13b9) (ReplayFast.packedGroup 6 0x13944518927253a1e4498e87fb2e0e2b348c18b9282bf1e2c0af938898f7083c63d50b38f16581a84cc58f199e16544508cc8a11b29944638c1f210f163c667906b8b3241aa837ce3319c941ae2ca8cc91c663292833c5170db63e9a832c4052f51417e115841d073e1e8c9df948b2cca037c071812b298d05b63fa95a502d93c660e587d9084e03246e78ea71e324cd282ec6d71301416e3ff86fd0ebd24462ee8910a07f4d1c31091dea0330614b334ff58e4a404a67ec96b19f92606274924508be26027f1c3c502613f4eb1a8d7c9f730ff41f04f19856e57da77fc03508cd37c602b81a4823b42449ae878e80d701ac02f801481eb047402e80f4993702bca7641638012058a19acdf10b8d08661f28335264d038614a829704320f3c13293bb03fa07e42da80e1028a326a2e9c2f91e310daea538a93196108c69dd85ad0b5607f40fd83cd01c232c4a92813081230fbc12d8d6311463c940484135a3323bfc1b58d030462032c05891a9002902462e983ef114622948cc88491a0658a4b9781d70076026404881349f4f0c0caf44fa393de12021bac3c506e90c5618a8147283d23562fd88d49f371e9cb604f9782fe56bca6741819e3a18b209ac13503013dce12d8d63194258ca217c389237610ba7b0c3d50626344a003c895000d10c620384308bab0c2c1c1952c840f17541034eff87aa3bfa7a6c4212d25055642981ea828b05140aa801497b73d343d183a12c921f321d4c2f5041e0ea45ed4f3dacbe5e8a79cc7f526713cb610c8014912317dc99a842709a6360c4484f278ffe515a790c5f726d13c7620e822b073e50e4b424f118bae156a11cc3f704713c2e78d8cce9dcf0f1c1349508943b5b4cbcd447d943a11f2766c79506cd1fcea6f943e866b46e419a47ad8f5a1fca759ceb30e3e5a7a759d0050e5e4122756c9351d493aa62ea972e9d471c848244e958be2210250ec74f13dd24e60799059127228724f7c67924220afa49cc6ed14cd24d649a8097012a27ba49ac935013a24e2730c801291d19063d086409cb729b453a95bb1469393e17f91fa9c8f1a741d58217060656aa63dc5fd084e4cd4ae6959896f30fe43ec84270bfa2de499a95cd1d4e53d479195152dee54ec15b80c9261653a2528c7ff1b9d056e99a8a511d4e065463d815b196138d6ba3962b034910263d194e9260619ec18781cb08421f642044e17971652644e8442f87120f9421748ad859222b26ecce4f159d372e1f384031b9537361fa96a89b8b0fc49ea4db599ae1fdc66d4da181a227726c2cc032a322efa574ca5115d203748f68a25240e0f140568c7b2c12507a6acc78b0fa51d0637587409a2f277416d8cd699a30b4416789e8994705e4586498f8caa263a5bcc3fb01662de264fc22b26053236213861f1a5931d621381cb0fb2098caa982e301ca22746968f61057531c65af906a98bb166464f4c238bfa109ca9e8ea698231ffc6ff93a097fb03c4aaf4aa198462a8409d8ad096f34cd47538f2318ba077a5afc2e30fb21094aa9826307ee511ca1180df1e3a50dc67a96f495df032c3734ae784d20a92572d5271a252a964188c48910322049934a1187aa0f1c1a8409f873e0bac115809f01b2374c6da965c939f25f49f9895a92e7084406c86e692cf202c752496588323f8a4a9c58f199d223e4708927111d23f62c78ce6918f163c462c10d199d223e78d8c2e9047163c6384739aa065072339c5e719a1068672183df0ce506663d4841d03920fe41ca88b5061e54847d381a1268218b40cc8e4b2bfa586c00a834f0df709a419d4617880a3f522d2c7fb19850e166e6892a833f273ca4c8b88821b001465d410394222514a5089f4800b001408681030bf6417450c4103833e1fd40868103070a1694adc86170ffa1fdc524461794e61fec52245a5833e040c1c28e211e3d0e162ff810d033e040c1c284c58fea56e40b64385820617fc002810d0bf64174293819f19f238842fd905d1f26005c11380970dca1fd421180c71dbe1b0c17388270762110c62a8ec9070a30aa16ec5790f910a161759572820700140cf87f505ba336c0cf84c51046185c086819f000a1fd41778ead159a41dc06593f3109a20e404e810313b9067e532819f0c2e28620cfc19f021a38842d2861718ee1ce475380cb295a277404b82d5050a2bdc41d45a5833e2a6c086419f8c2e286466d819f0b4a17348148822833f169430b810d000a005c0cf89eb2dce17342f4860311d622ac4e383871361067e00b96e70b9a067c4ef85e9099e180c3c888eb1156271c1c0948a8b4b185c37d833f0b49209e0cf97c88b4b1bec30b8017000a17fc37285a5104633e44088c8f0d861cd6293916c8b4b1bec30b80170dca173406387351046025c41394a127e616942f4884d118e33c2413c0971ab63a7a411c6170e73005c5c9473593121cd42f489ea8e6b27a478889628df7185c50c810d000a1bec7fa8c768df7185c00b80c70df617340028c771016210c39c882311c61cd4301482390924fcc551896315560e1404b83b11d991ce6002861719b6210c00b85cd0bd2180c47188491bb22a3a39ac5e919b51beea56810c8c2f04342fd905d0009184e16a83e71a2d08de1f48e34821b299408687f5000a523c11b8d8d021913163fd8c7687730bac37d9612846f043400282e70c25)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc0ef83e129d2428c3128d3721211b1e2e786c68ee71dcc18d49f3812a024c5a7496598561fdc616406780ce307a444d6032f35219670f80d729d11b1e2828de28d3f1a7ca9545e3842e5c3a033c889100e019a1ebc50f1c5508c62f183d680cf019c363823084ff161c637423180ce09fc118888912ca277c8538965083251ac9ca8ccf0bce1fd4432850529422e9a4b2c96513b9270e2c389d492cb173c1b7886588324e5466789f32322219447fc587198d23f66918c5e8cef1e2ca5c423198ee19dc20c9395232208c4432c24b2b2519de8d58f6328be30f42d593112bd909fe033827f10ca19dc51e88c709c62aba432c27f00ce2192444c06718ed219663b8a6507e2231c432876512a5219666d895312be231c1f884191c7a16542cc886510f738cc55c4865ae0e0dbc569484d821a1d962f093eb1a0a07923b0c78b1c66115482587c884df170c137470d9c66322213fc27f00ce1b1e63b86778832381a204cd9b2a6216dcaa2427f80ce09fc6da89f318ed0a2ea9a828b19dd09fe033827f118e102453344c589f65282204c4c5021a333c4a784110bd216342048a472956528442384fb124e292c3f083a7196d13162e78a7106de5ef44a6894484ff131466d84bb0c3a33ec5c989dd04b60fbc20885e90faa1c3c2e794ab01260b2c4278847109a29ec493887b0fc2290c13f86650eca1bbc31e881511fe1b1a30ec58f14c913162e78cdb098a16542c78599199e18744ea836f198d18762e78cd706de38cc4e144c59a965ef453144098b1e291c4b28a1686b71404a50415b87fa3c6206ec8c7144d019e0338c1e814302dc36d972d1c31019e5f2835b0142056c99a8ea701ba019c9dd415b8c3a056c262810d08120fdc1d58c7a898b056c30e9187159a02dc21384c50e1a1fd40648dcf2a3619dc36e8f9e8e1b1d8453882d10e1a5c7a3b0c40311fa0b446f7870d02725c82386c4031bde04cc56485112c95131620485fd0fb2072c3d0854b0e1a29942ff842b098a100c3b082d11bde04e4664476198aa2224670415b8c3a1d84086815b10ca231c436c7fd14e1219646390ff13ed056e0ad8b788ec310ac2ff87610ffa131447e8a708ec3138c3b0886513f6163c56d48658ec2219456647618ec2100c4368def02665c7c3c594b9159329942c78c5c90db0b241688ba28ec3072c3ec85fd0f42152c386886d0806311c664888914c91c3691a8e3300a24cc49ad461dacb634dc3ff8e471b9d0ea62f38a6086d706549fd42319592161c56340e187ce0b24afa40a186b610ac11880a10fea1fec0c980e100e629d2070c2fd07ee1b6c28b93190c3a1d8413386950e190286118835b20de336c07080a1159a0284b86836b22da24ac424917d2e5e04cc04783a8a2db4a743c8916c81c310ac2ff80e11022336c07991bba0b246e63768cd681c302dc1fb86db05fa038253ac8c714e941be8378cdaa35f1e2c8c7c537029a4dc2837c35b20de2b34271916aa0df08c41ad906f22d7231c532506f8bd20fa442080b719ae1b6c7cf4231899245aa056c5990b1e165465a906f19d502868d5945f015a0284118516b97260d6c8b58cdb1ac6228c493929d0f220dac8b6cccf1e360eb4a648c4686d7019c1b5516b86b645ac43283f929a635ac463971d14bd45ae5669087118e43fe5098d1f14a9421e8438a64a11b0c1c4c7900aa01314145654a598a0a13ec52c4d93804a4b7a6c7d16b172521ae3ca8ddc86c3173c3fd900886b70d6c8468c1f06c233ec61e89dd1966179c4358a99177633fe200874a90d7179c2018acd0e971ff42e783e927310d863fe870f08560c1c4c78cff22da1d2c4ce8b49153214141b094a08e972774387842b060e263c67f916d0e960d861b085e7199d1d2e28287fd1e0a1d2c7b34361875a21ac0c687a106c2311a67fc70f0856263c18387fd0bfe33fa660cae1174e52ac4f5435b86b62f92659c3f7075a072c20f830f2992558cab2943886b70d6c60f45b3875a1e2c71f94050fa61f34189942886b716cc846835b110733ec2c687b180f227222d9d08d06b616cc66b87b1099116ce846835b187a33ec2d98cd70f6317f41d68d370f12581499145b38b660b3c1d6840319e22b7444195890f1633042c687b1196530f60a8945f285a02e405385ab277658e40fd45b3859e100c2d98c3d15c256246614c3dae1a0eb4441878b1a5e55843c89287099d16ce36d8c3d0b1a161c65a85b319c930f61d688830f161ec42c68ca49107161c56a83e909ca228c493929d1e361e44a648c4c86b7277460f82cf0806423421585ff075a30f4441830721fe1fd40b680c91d0231545d186eb07ce096c7538d931b1e3fe47f380cb06b543fe87f916d9ec6517c9888ea6a1ff220c78284e5114a21245c894ab1595220e1d682cf080634dc6fd87890dd63a9c06590ff17264b94441884922d752ac56650ff9ec63e84a2f4c3da11a0b3c21585ff187a064c86ac30719ff20448054c3d99b60eb467f8ccf21aa43fc1fc81e323565ba42d591a7187a2d8c3ca8ae3099d30f63fd8d632052228c27d8587124e3c6c61e50ff8ff617a416784031e0a5c3427285a3114613ec4938f1b253a1e44a648c3ea1ab1fec1d68f631e0a139445189271e364a742c387912992435407d8b60a1ab1394452884929563d8c5664cff8ff617ec0c68cff1e0a) (ReplayFast.packedGroup 6 0x20448d78d54928706743558d5890db1e2c21181cb0bf638cc8c7803f2a4e21b491a48df8f16237a017c46102c200bcb1247398f121ce246cc8c714b920863698afe805300a48b5473994365394064447d9006414a18cc31d05f2108c8c942b5821a333c2f388c70e7108567e5856922a900a618e82f908460c646ff802901ca0bc428b809f0d520eac1dc8069032e01dc10a87d30f9e1a543da846906260ad4947873d10410ad603484e3078e0d449338d10842b0bc43c487851d625074947402991b20c7417c831905d60eac15a8ccf08fa00a410a807b002201245da402985d60eac354809f1bfe1e243c2941d2a1e00a403d822f1e461ed471742b585d60eac35484230bf6548492691a31cf6085415c82b5045e12dc36b906891b30c7461582f8904332ac8d1438fa682392a18cc3191b7a399c18e82f9071e108c0e5826307ee0b7c107968b11b2554ca818ae52a2d0e3e2ff8c8d2f8e0ba403b900b12860e3c4108ca905ae2852646c19d18575c7c038924c833b17fc29483472089065e07284232be606740cb8d31175302c43af4ba387aa0f1cb174899a32e1f4218cc3ab17460c7417c8ea706320acc2a5971e86330c7417c8a1b1d4e039c2fe88db11324cd4211877b042a3554854951506a60d4411f83c7057a1f9c18c94e494371e243c287b714352e8e18e82f90bfe51bc408477bab1a009c9334215842a569a39cc8cb018e3ab408146978846072c131942b07ee1ce4be643d78a1e1a5c36b83d70ef529760638103126a3a6a465c8cb128d2966a4d96f683af0fbc2e781d694930cfca78494d91c6212447089270b9e52645b18f1b174d25164a68a59128928be1ea830f1919187e1ea861e94375394a74486d896a34c2432ce632c391fde171826307ee33d23cec05710c91d7e13491a88dc314ccb1346958c4a18843da42fb85f6251a32bc5cf13f5174e35b86e0898b3394add8c4c88f3315428289b0874b28b4add8a48872f5774672438f8ac65c7a17cc61d0009089e4368a46833f28bcadd8a5c81230d7c6224005999e02440cf8005044d0aae4238e48854313144ba400589764e8c00242278122067c25d8005074a2f9434a82a10fea0aac113805b28d6106c32b8cd70fee4a7c5d342279c423e4c72e822685571d7c00b42a197ca1a54048819f097600141f8879d0556005c2e982f919ae12ec0028017081e17342ff84f908f25e5415042ab89760014155805b072e2b2c5d1825b27e60fbc678884710923c941c78c54855712ec2e682aa872f17ac1cb92ad11c621246ec479d9c42024234ac091033e2f940338e2116520e5c59e419f8d2a02440cf93a30fea51ac20d8db4833f067c34a93a30121067e048869517ca067c7108cbb1b7e335c02d970719b65ef427f8ba8833f1a548378be50f3a30acb868017139a17acaaa882b1a0a214c50d8849033d30ae0338be520de1a543ce8dbf002e30aa58ed707163930aeb838939081e17ac6158e1303e2214c42489dd29562e8a615cd0513b92c7668289d49273257c804882a8f3b005c8d58f630b920aae37285ff067e149c41582aa8f1b29940ba8c468ebf0be4222475da8d2331a34ac10d20d62992264c4c9165916963ae875f0d2a1b5a275c6d722f10dbe2e7836e89931bb459440918122333a133cded00ea5da2050c8c714ad0246050893917ca019c7238c77099231dc133810d165616943ce810d09d61e34048479d8b9a26cc086805b13b91696039801684cf391c63285a518ca2c74086807304cd1e3603a8d2e84cf17ac133879d0f19099e2f5810d00b6099c6a9878d9a3a2732275c5cd1366257c68f898284cf384467d40a1999e24e40508c770ff61fd46158cda81eb285c28e8a8e8143099c63b9521127241bc5f280f5152636fc0508091835e391c6648acd1726024466d40f59272099c63b8be520de103c03380f5175e42cc0998acd1bde0b245c942678bc222841fc8baf152605440f3c1e70323018405440a187ee33ec36d9319016e0bf464d878d254a145c1338191014236dc2754c2baa4230aa839c3cf07864c6467d40a1814233ea837c06716553e9e36b8fa69c8f54843ff8c2b8f4233cc2a386f5096e18b434e87c884cb1ffc61540f587ee33ec98c80b705fa145c13280f4927324e471eccd70ffa31da535c8c714d5281e4638a06927324e46674e2ba9aa45ea49cc93919ad38662e58ce09c27207c4ed493997ca019c63b89391656384c1688e192d8e2b3270cc4f91975384e086805b11422cac19f92db10562772703c4f9163924e659589391b7e4b6c6828dbf1b0333244ee8593175301d465249398bfe381c40880f317523324719893920b216646c04e079a462eba6bac5cb165d352e68289bc9a4717e43d08d691c6614cc85980510af6483c9148e129a0b14144154cb7816e0a520bec8c71481026e1f38d1c800f0fa42e784050bd64ab427c88e111c623acb789199109222ac8bd94cf1d5210cc01d817d071601fc04d800695930fc45648e3e98f7141452544eb850e3e942c084eb08ee1b7262fcdbf00f234ba62ec7ff187b1e8ca484c2b875a33cc6ba85470dea12da5bcc4f914952ba62fc8f2695930f3471e4135882604d255cc98f21a9292e0bf885080cf019c5f2496b95d225ac0a595b703f1077e40194168067072c83983fb0042469cae69605249e)) (q (ReplayFast.packedGroup 6 0x16ec6dc82e510224c0c1588f4c815b05840178199063a0be43f68017015906660178cfb0bce05840148199128a2ec430188e12332087650594cf1469001e4f880071465066618e82f9005e56c467d85e702c200a48c3865703320874516894118f6291210ec94f03ba27ea0ccca09140224dc4ff8cff13d9038e7c4856d205902de3ec84252aa60fdc17180b701c60f240dd40e387ee098c17180b7011a1fdc14b96a301c600520b0c58f063a0be401788c704c633ec17180b7237d02b601480559cb6282a017c02f22d500c6a0e830f072a22d472686d71d6241a2017ca65015a0c7417c802f0fea163c2ca859910860154a69816100621a9c287876080ab210c3fa80550dfa151c667405580aa32020b0c78b0bba109437e947f1a8211bca8d85b50b6e1e7c36b927d1a7a1a7422f87590abe13b432c82f102c21bec060402f863a0be42c78595043a00bca6982410bd610145cc8cdf07ce06647ea8c4c805f08742cc85950b1e02b418e82f91e0a09042f5851d080a3f54017887b199d00be55d8aa9005e2b42120c5990b2a163c0148b2f163638cc599421d843a163c2ca8599048100be3538395005e4eca120cc610e1a320210ec0ad063a210c17c420194fe25dca4c8af48353231c11388c50bce2ec45388a0b142e291c52d83e705ae101427c85a2815b02b48b5419f918e282a07ac50513b902b653290990159037e28284ff139102b618e82f9015a1fd48298e3c815b037c53880df015a03d456e851d191d03d60148b2881bf29940cf80f5015a06a455a8adb01be2a3a0d4c0ad0a3a208a0cfc0f50052163c59940f5833e17ac0d4820101ea3c1428e84051faa5e8c5708aab11462dec4744201815a00a43a28d23192506a60cf85eb015a0c7417c841303522ad45478f051faa5e8c55588a3083a0c3cbe541a9833e02b428e8c76815b201c5328953015a1cdc3c5960f0b322e02056c19f015a0c7417c87e50e6e1e2cb0790b3026637f442381d70b322af20cfc02916550286463810d033e02820cdc3a51481037ebaf919b2f45029656b95bb1551023613480df096a0294046416d8a2233ba071c0e31ec103962f38b26815f4a24b6e403198c21fec65a402980520c7417c8031118e02bc6ff8843014502be3fa842328b6089a018c029063a0be40188dff10863632018c31d05f200a43fa80312cc60392018c0310bba00a43fa878b063a0be421185ff0886064c0b680c92a365394120845f1d4e549c29b9712806300a418e82f900620e9c057819b1bfe231c051419b874e040e4638226815f0c7417c803100521fd405782f10a2e040c1d58dde829b0c3c15280d5069d040e3c48785283a1692057c3a72f22064a018c0290fea0c7417c80af063a0be401880e911ba00a40818d8d182200a43fa831d05f2108c0c9933501921bfc380951b0ef618b2057ce67015d01563fd8ce48063015418e82f905d600a4018810380521fd418e82f90846516a072cdb5005102be4638f01044e37fc53a40a39e02299a02ac3ab00521fd418e82f9084601546ef87890f0a507416083b91d6101563fa8423088600c67538192805f22d43c487851c963ac436b941d20d100a618e82f9005200bc0cd82df021a108c0e583f704c6540c01880e518ea1a5cbe682bb0ca219ec05780a300aa48545d6405584c6108c15d878b1ebe08b4a8a4031821a072c72183f704c61e2c211805501ce03a40818337052200c48f0835480634abc0b08f23006207f42da95d2820703a4073810323c25c62081c3f704c65cfc67a810280ab0eac08681cb1c861e2c02a410387ee098c21181cb00aa039c07495272dea4fec06a86ce80ab108c0fc861f1ebd00be1d5802f063a0be41758029005e066c4638bb1021a0c7417c8dff0f1617fc02a80e51f42333c05888cb29ce29d4301810311b20ad447089350a461d343a98747124e3a7c74e8e97090e3a8478d88f9170d015602a831d05f2027c0174055833600bc0148311021a0c7417c8dff0f16108c1ab8055040216d42d580fb0aae1a5403b846680ab0c7417c80290f16066c08684230c3e087415d80550352053411f8352862300bc18e82f9013e0c7417c842303f20c7417c802f0052066c354810d199e179c463878b0846187c10e92d105821f4c465874711b1066e1d5819a84831774230816123ee157c79195c8843b1e2c1e3899906a1066e18e82f900521e2c1ab819b231e549a0cdc31d05f2108c0fc831d05f200a43c5835710da00bc04f918f2b6d065e2e785cd13e900be8b5831d05f20c6417483ab005d02c62f48672805f0c7417c80290632065c072878b084617fc017819b016234b451794f5043a0324a8d8fbd29c90876211878b01ca00bc10e91af002908769d6950f0bc653943f392aa8163108c3c580e5005e066c0cb83a7102208741ea83110c3e0aec100822d0b6e0054058808c843b108c3c580e5005e066c0cb821d029a0d4c1a883c705760b0412087ca843b039419d93ad04390cee21181cb06a20d3c19d826900ba00520cdc0e5061e0dac0cd821d97520052017c5dd08c2058410e8ba3005e157c29a8d12832f1b840cb43a7874e233218cd16b00521e2c18e82f90bfe0c641d5835712850c6618c831d05ce0be23e5c8b10f950c6618c83ab11bd250e4a18811231e355246fc31d05f200a42ff88df1286) (q (ReplayFast.packedGroup 6 0x79e18e8031000a161c00380a50ac62e640e8d1cb1a6a09020a0c31d000e01cc18e8031000a161c2c680a517ca2e644c48ba71702472c4d995bb298a2d7207dc31d000e029401883ad000a4e7464b835102a20fe4bd8824b1ded029618e8031000e001405297072e1a05643c582b4814b0c740038073063a00c400285870b1a03ec05281410bce2f9400381d103ce34d449c41e7956225847828d1c83a30c7400380550f6103ee18e80072be202960a080a501f60c7401880050b1a2f9420780070bce31dc6b188a32332249c0f7856b253a01d465a40fb814a050418e803117ca001c1d680050bfe2ae42c681d102b2070407d807902de1e4497e8cb483a3161c20789e32a9a015416591992d7e2ac2052c141063a001c018800517ca0fc4052830f1c7e161c0e8947715aa0fc418e8007061e38fc02a89e283a30fc418e8007061e38fc0188be5000a38e458e89e100aa2b4a052c141063a00c40028be5000e161c0e88ac928ee029402a89e52b7626b20e8c31d006200140a0800717ca01cc2f3893900aa5ce40144141863a00c45f28007000a179c2c681d1063a00c4002858d0282079c11b800683cf0c3c18e8007006200141f88e3f0535050618e8031000e00140a081e71a6a0a6a0f3c141063a00c45f280050bce158c00381e70b1a0a6c0ac878b040207467828d1d03a108061a094b916cd079e18e95f1000d050618e8031000a179c2b18be5000e05041718f051a3a16340e8c07300f225fa0a0c31d006200140038141159207420a0c31d006200145f2800700e605044c58d05174907462b183190621016e6b18ca101c10156831954c8063015402d803104d6534c53e4031863a001c039831d000e015402d85ff18be564c10b878b075a05640e8842b00f20704697804904a2463c9b887d3248606b429a87a3006220420e8c31d000e015402d878b02b209ac0e893cd162d074602a826b063a001c02d8c5f199e179c19b82a10f160eb40ac81d11086018458881c1231e06b20e8c1d1063a001c02a805b18be333c2f385cf04d62c5c23e829711c2238c493884903ce3c6c100433780aa2bcc135c31d000e01cc18e800700b605641d6878b2b260d5c508821704d64e748e594e71c622284aff87af0a6a0f343628241999e31dc5c9824111464664a678c4684831014120426b863a001c02d9593042e1e2c1d6815900aa317c135806100f20704697918f26e206b429a803084d70c74003805b18be333c2f5826b052f0c7400381590f160a5c301970d056b1634a5c973a852f0cfca5c834684d70c74003805b075a056447091991c560c74003805b0f1605641358c9f06464f34649426b863a001c02d8c5f199e23848cc94cf0bd6079a120d77b1c4a27a211bc07916cd079e0148aaa80b70c74003807300aa016cbab831d000e0154120805b046e09ac0a882b51aea079c4b8924920522cf2135c05500b62bca11bc05500b651bc58b405b863a001c039805a81431ffca3f405b8482016c18e800706920eb40508ccf02a20154175806106a20fe43ff826b28fe4aa4a9c40a18482016c19b80a100aa0c740038151056a54841a482372332228c14b89dc846f0c7400383ad080a17ac0a883f9046e07c219bc31d000e016c9d18c7681430d54120805b066e548418e800727462dac0f380a101965bc4571898881430c74003824102a2016c1d683f9014108de06580a185d656341dc8eb1283a028415f83cd047e0d3202dc24100b608dc18e8267000d08de18e800704820d2402d833b199e0dac11b85cb1c323cf46264237880a17ac2c3838f188a08dc4f0438f87ce4e644f1436b80b60d5614d8cce86a3161c262434982a20fe40e4830f083a0e3c6934141ab762d8a02dc33b063a001c120805b0282079cb7483e7067e186c16a82d713d1050619d842b0bfe0c74003824102a20ad44088337063a001c02d8a9302a256340f3833f0bd617fcb78860311c246648bd803b00da01e4030843d0a5600548a08f7d00fa05021a0cb7316b62da45bc8b6e867751bc63b41e7952605441fc85e103cd0cde2e58b988633161cadd8b6086232e6c2c38b9e85c75d545bb426b8ffe511c6a083d5078e09acafe8d3c856b0eb4a9087a1273e1c0437f94e5096e191c3e7424184820c746c08006848309045c9429b8b0e2e3a120cacd04820a6c42185eb05632f2ca50429b83ba31da14bc2d5161e5432120c0551655007eb14801f1a0508deb2f8e24843b29dc1a08aea833705fc5dc4145861e57640a28199839e2b9a0cbc7850e710156211831d000e529403c806d00aa5da20bec349053502de8d18269259102861758f5a80ab108cab88dc30f5500be4e789b4805326c423c94a116c5001e17c802f02c202b400395b1044e2d7c0514007805e0c7417c80ad05c60684056802f063a0be40038b5f0052098c1fb9319021a058402a4007805e0c7417c80ad02c200a400380b7021a2ec46a283a90c0623848cc810d043a29b2003c199005e0c7417c80ad05c605841318029210e35fc086819702fa08dc050819b000e05fcadd885109f229ca11bc17d032e280c5048a0d140227fc27c840710d505f60869763140e295c0be8a3114d629bc4fc823725590666017831d2b620be2056c0ad02c200bc18e82f92d0e089c3f680a2815b00bc18e82f90bfe56c40568e430342) (ReplayFast.packedGroup 6 0x1cc04085ff005203ec9ce881106fe03ec040939d0bfe2044014807313b601cc3e086e50bfe273427c8734833b00c45b48779169903ee0148073067e17fc29380c70bce2b3407d94a11d3602545c540fb80e600a419f85ff0a4e1b9406387c11dbe02164ae8acc80530204606802880df14142e783e9152900a607d8acd0bce00a41cc818b0b9e020403985ff00de070410b813300ce575442488e30c0601e41a34029959a02142f38073005103ee56680850bce01cc07d802882af006433e937e81f7062c03980810bfe0e840378217157102de22a85dd29722dfc2ab408580f2067403980b7083203ec90980670bfe02041d9806f159a173c1ac85dd006214a41a38157010a4fa40e092df2e6d02161d9806f292614a47ec803f0f0e0fb420c85630396060c9dd91cd0eda07dc047808503b64ffc19287b7224e159c88c41f78bba072c13984e703ee1542042c3ed011e02140ed83e1064a10ec894419d959a03ec0338073016e106404083b30b9e06740fe81c10b6a04ccbc28455068e055caea419d81f6019c03980b70832484c2ff8081076601bc56693bb03f2473c1e5807907da173c2ee81cb006217fc29483472db63f640ab819d03ee020c6b68d49208107e62ff808100e602dc1d9806f2776106407d921300ce2b3403c83ed0832173c1ac85dd039600c42ff803f0a520d1cb6d97830876055c0ce81f7215506768d185b526e25e14099845f03b6023c13941578b9e179ca4f40fb8bfe020403980b7076601bc20c8acd0b9e0d642f38031042e060c9dd952704d21d7c8d1808f0b6a0674a4982e7270a0aec375822100f20d1c07d894d0c0503ee040821702de0d642f3856300e603ec185815713161e541b4419d81022b342e785e700e64dc4bc2813308aa0d1c173829b239d02de03985ff102242340408423016e07e407480e7240a090205bc031010206741fe85ff06b201cc03780b6833b01cc2ff88112ab2067214dc3e3293e076a13fcfc90ad2454a139d6910ba646a210bcbb5028e07020abc217084617fc0c189992a4e468c0ab85b5288614a41a38fd905ce09cc192912504f24372139cf7b04f23dc20abc2e710c901be0ab846100de14a401293e084830ed40e040b78846072c0c193bb2a4e1db405b4217842e2ed40a3853726e1085e21181831332549c9b885b52345079e0ab84610ab9074629984da829f0f940f3408199920904664807319b607440a78587199e0204a5394a50786541c2d694ad272a48342f492f70f221f844988933119222ac01889dd18ee06ac35984e517a9053e84582168163469c05885ab029e00940f0426787425ae20e8c073010217840108217294e5294b4b83c303ca050e02380a882830b3c5a44021ad7a00840c19037277500862118bb503fa050c01085b51fc502c68d3818b210102061338b9900e6020413380b100ce07440a084270bfa09cc0498c6f1006468c6c98ea484e7099c56a4141930a25844dc83eb0386550440189ad1b760c2c0a041d18162020401881d104e63a9a0e8c0b104ce01cc6678b8f13862b1c2e7918317b902c6058826701020a5c5b681d104fe333a14bc8032d9909fe2f380730102099c4ea8dff15aa18fc47f40b1810200c413f80b11d4d09fe66785e704ce0204039907b1bfe09fc56a829716c233fc5cb42978b9e304c31f8401189509fe6ff9659130a26b44f08401071d02c69ca80b084cf085c0408ea70062099c139c18d272a109c3d08a9b0a9636a41fe92f7056e04746be854884cf020410b81d1a72a3a9c01880b187fa109c83d939f0f420adc2a492f6810302c49ca81d10102099c665827318dd02c60e8808104fe02c40338267052e332c5c785e90faa173c049863f17ba331c208825b05960ecc40583bf20350a5e03383ed0b9e320c5e08b6d19161f54208825b2956213c42383090616249c61887e10316107c1d09232816309fc0e8808104ce31bc0588b8f0c7e41c4663427f83a202041338ccb04e70d845c742678102098603989d483a32b1c040c0810b0e333c9ca8c7681032b340e185cb00e60fa40e880672c8a04f4423884b1092249c44688a511c620c42c38ccf031a099c3ea85e9080e2fec94e86031bde290c1c087910cca1c8497b852d0b521ac413f841f06f20c2444b8081053e1bcc482890704c2226c13987970ec60cca13fc3e913560d842728b3e84cf019cb228849114a04f41f4826709ca2f9a133c42b108a26fc6f741d1959a01cc0e88587104e333a0e8c5cb03a2099c09e8bfb04d70e0c6234267880e172c01880fb18262d420e8c03104ce21244528aa503a1099eb2289a91c762d62120d3f9042f161c66742039e36462441841e7870610c20e8c03118590506aa089ad1d4e032c40193ff01920b1cb3186eb0782265a07dc03113490296a018cd680b742448424031863a00c4033805b000a001c2c680791635016e18e8007014a559c18e8007014a00c4002856304ce016c0a080fb063a001c0528031000a158c0e8831d000a161c5f2840f000e0eb42f3827f07ce358c1c78d1d114627848cc8c5d299e26b202dc14101f60c7400380a5006200142b18be500b6099c0f3405bab26472ca738203011e016c100cc932b7630ca0f3c5870ac6278caa691991146358cbac414181f6029418e8007006200140a0858d0b0e079c6f6807516f9)))) (q (q (ReplayFast.packedGroup 6 0x161c65f405398ee2e4c05083e7010203ec71288a32332014c8bd816f019a35a466794cf02a6389c62340cd8bd6347420282a1199e4b6c5f293992442335a029c19d199e03ec05085eb080a3894451919903e2033c066917b124e0b541f380810062014c0a9961f2aae336c60f898d0eee4a745218c47065e1994792817b0f26097c1024053833a333c05080fb010200c42f584051c4a228c8cc81f1019e0334065917b02de249c1f38d1d05aa336c60f92db19922f9494e90290b26192c3c884f1194a0a1c22c80530536311a0cec0a10bd603ec71288a307ce347415091990bd610140f880cb124e02042c6819d196a2fe4263864b13350a862c38cc8853f066c4d8429b9e4a097c09f4275884a1e8ca8f427389b21562137c4c915f109a6209840f1791099e2e689b28483459c89b84c31db906160c28314846f1ffc28b82f10dfa35043cc85a4810331dc0398081014207744ee408181022a2c4af8e25046722944248d8e82431634667409989a22c6c2c68b32803f23848cc962911c621242e781d72ed602640909199003d027e0e7809e83c71e8c02941cda332249c0cec90f2c51066e1c1819a81d31aa482d40b788062be2050c029165502060148a7c80b705ac0e6855280a70e84b70841d20320052014c0290102014c02d83b30339016e014805300e602842ff8527067e200c82240538052109c2fe8073010203a470e80e90052109c2fe87d900e602040e5803100b63a9c0c68e5f0a6615f445d8d3300a61dc407780891f71016e0188073014200a402d808107fa03a405b969703c60cfa02dc0730052333c01883fd01d2020402d80b72d2e078e0f18a5080b700c41fe80a100e6031c0748029084e1f640e585ff0a4e1b94183898f21fa440c76087c11d4e032cb4b8233046e1f9c02d9101031615ac7d94237a522061a119cacb2446247c5c440e9816e03a404080e7240a00a4bbc802b0aba02c6058964929d102de7538028814300a4050808100e617fc0e587d90bfa109cae693350306027c29a85bd076602dc40182971f7a111caa296908143020403980290bfa109c1198d07014108cea4680212a8902de69b87ff076a3ef2058d649213502860148073010200c41fe80a1016e08cc11b80b11a5a5a5c0f14237810201cc01480a1016e37fc119c4f1068e115482592910f724a9ca6540b7814200a46e787ff010201cc01480b729d213c42138347207e484ca9a40b7a9d2109c2fe8d572c9202dc1a341f9aaee480a0f1c4270fb2072c75a92cb1bf5067669b87ff1f7902c60398029084e1f640e58031033902860508029016200c41fe8073266a109c3ec81cb033b0db4a9f40a1805202c42fe80a10339076e2ee855b0aba14dc230881c833b00c41fe80730052109c2fe87d9010217fc99a81cb0312060c1b6809f26820f842de8269240a4eec230855d2c3a0094b4840b180e600a46678081006217fc6e7819d0ffe53a41fe84270fb2072c81f8307131e42440ed81e31a5a02c4b4b960306364b7c1d0837b2d2208cc2598fd283c7062cb1f41db87c209bc75c9690833b00a4a7480812c92079cbbc40b195f614a487791010ada3eca04fc5dd0b8e12d44884029805202c40408029199e17ec0c6931d1a42027c66d80fb033a13ec923887f06c22e120ced70d0f221ea42678ddd081a30ba058d395199d027e0408029199e17740e585fb031a14cc2be931d08f61f74259856e805f1b5c1b1402983b6067404f8029005e02c40408153273a099c0f1858d046d078e1018b62816302049ce803100ce4a045a78b4d0b9a133c3ca80b11695076e014802f013e06740ed80791929076e0188081273a076c0a982670bce078cb7c888f0c05078e81482030b9a30fa0edd281180640a42e68c16833b027c0178029010201cc0f183c302a652349ce803104ce269c4de8079020a16d44d581fd06160e0c6c3410582a6177c97a85590f0e53da04fc02f010200a40a9939d0bce01cc0188a1f020a2d6404f8b770c06099c475888716c904160148081005e0674039948d03c6023c1f1939d0bce287c3658c7905aa180c2d188e5080220e408280cb295231620cec07313bd00be0408c0d00530904017802915c607e204fc98b09f62e32014c02f00e609040638029013e06740ed809309f60d844b38c6483b700bc0398241143201cc4e6419d805e01cc12086ca813f0904017887f04e500be01493a303b600bc12080290bce01cc13a85cf00e600c45ab83ed131206743bc82031bce2d74167809f168509d62e7803113162e345ac87510c05076e017824100522a2454885cd00e625549d1803115062a1c1f282031bce2a1404f8a80805f00a49d185e704ea52842e781c3048201cc018829b0c06238c4758849115600bc9f981d72ed6076c4e9429ba942173c4d189a1013a527c754427580524e8c12082732e1a2ad48148ae084e701cc4af4241972609049d18028848303ec1208acd06c231da120c02901f609042808acf1926173c039808118260b541de8a7b0d7e0d8c65a4241805203ec018824104e602042f394a100e62ad420382032f9e2aac451818b083e0e844938317253a1e442c685670ad60dec55e850f06c65cac7df42738bce528457042418bce528455141f980e6260a0fbc9bd040626c20edc3eb0faa101c3488275138d03ee03989dc8053) (ReplayFast.packedGroup 6 0xc6a091c01b003e2812056c2fb1e8d028eaa897788037006c4a8812318ed006e0918d8d0146006c0568265199e34d4150401b8036307a091d6611b6a201c0919661003625945838e2100ce333c14b82bc8247598400d896527ce598400d89651c42333c1428123057b163c5144123acc2048c00d89651c42333c3fa8c9715460154a558be5108e4664a678587184a2f6c5ff428580362d5a091c01b0146269a00dc123003636d2135c3eb0596169a11bd6fd16d108861eb87832c1d086e6cd859f00c620ca0efc6a70a1e115426384af009a02a4677931b2c95048e00d96611b1903a61d094390fa10396b078455293a1e0c2759634819336844ce407d8bbe5b7a00dc01b01ca38f200dc21b0fea03a46e787912b4a03242fe8e210836039418e80a30bfe0ecc0ef8297199e11141f993351d4e5734740903f02de1e749a4960301de362403e86ad0c46087c03c8529068e3fb481e8fd9202240b474d863d25aa0c9400d80450cde21744098815063e0c9c29881230ecd03a620d87f51b9a4f9c074821b9c42187466740e99c42333c10d87f5044209ac1428b2b054234241d9841b046e5ed43c88fbd0f323ac416182bd01d22aaa161c0e916c50af636380cb05ce4e12142cbdb054109ae10d822116562b344e085050b9e378c5c9422181ca335a074c22101d108de37f964922e21f32110c22105ce0af2113c0490349086e05189dc832713ec61d40e98616102c7cb40e5acc2039205dc3e50175039607480a3182231dc05189dd01d20394a22819281cb03a43fa821b291e3504072879114ca2cac42a8c46843703a40c9c3e514ca2cac5f280bb871202ea0adc2e523b103a62ff87f50146056c6a086fd1a120a1417587990dae03a403c852282b731dc3fa83b50d52086c0ad965b1d02028c4ee83b50d52086c0c98079194a140469b86a12cb61aa418e87d30ca659542aa826b2245086e3d087d082b731dc3fa815b0146333c4ee8be5059e2cac24e8c4683d31884287869e833f286465d415b874230f2051d7ab014504f609b813c814738f46c687f502b6028ca478cce82b701cc05180050fea056c5f28227184e17ac0868ae920ce300c5328bff16ae0e1c0f4415b80e61fd40ad810d2b721e846798ae90a8e0b0c83386f5079a0ffc10d8745033e17ac5328389046e07a42b042378b2a2e620f4cdcb1d8a228a0cfc3e50fea0434833851714162bcc57e8b0d165e0b24185813b085e1ddc3ba8fa682b7028c66740dd82c2301a051d7ab1c7a5eac6c680730146056c0f480070fea067c20280dd0636145c83386b914ca5d7c42991991092228c11b85cf2efa576c3968be516ae30940478dcb06920e1c5ff423795322a8c19e8a8e833f001c3f78363046e2abc6c28a3c82b70d9c03980a30fea067c14d822702b6173c18d906707fa0da45058afd15e6100c456415b93f629f40ad820886cf028c039819f05361fd41b3906707fa2c4c1b4d0671e310d9e0398362833f1fd4ab68237033d089e0338b0682b7419c0ad41939c3e373a081c36706f60c5c1bc8d25078a0f5490482928147028c0c9810323de163c11341038326028c08182091e3d040e051819302061fd420d8e4e8327028c3fa8369261a064a1b4cc971c7a028e1b480a323de3632051c36904120dac6d380a286d751dc6c6836986361fd40398517016a2ebc6b583c507860f1c1b486d12c6a496c82e43698f3e579a1b3c6f50b6a381206ec7f51a821e4411b9445041228d45058367000e03721b1c20914790d86082948c811b02346b580b5275a28921add0a10aad0d5e0b08c1e86ab35ac1e1896b27ed0d462c7833a86931ffcaad8f270f463aec37a94332c6a3bac36b43418062289a09ec13d14bd0cee0398a64866f0f94420433380e6291a197c4f902410c861048a5a863701cc8b5431998fe161c6434315994a13fc66b4311930e31e2184ce0702410bc619082f085f3261c5df40ab8f4202ac2a342f188221f546d742e38726288204fc09f122105161c98144859b0b247b94053801e014a13ac39f04e90ae6174905e856b0fd442642b18c4a3c72134c40504d10aae1fa876482c306bc0b0429b863a0be2003c31d000d001618e8004825f04bc3b94209835e231a0ebc2b91a85067626a877e82431ff47b340a18b5628e2029c0130e7500de1648816805f1ff49cc4029904a575200fcb93033a007c0298037296e1e0c3c3947701420a6c2f5939d00520b3401789dd250e5282014c0530766007c01b97b70f220674a5b878310160a6c05085eb024252aca50884709f646644938d9f20c22fe40148cc28243014c1d9801f006e5edc3c8947701420a6c2e7819d273a27ac20990611bba24ac49384f110920aac0eb976b10d2385a01bc0a1053600dc2f582b113b900de03a801e80530bbc1eb401f994a007c05085eb05360d6c2e78073033a014c01883b310163eac3c183010d521f44b2a87910cfe58d410484f10c0623844718927109241849f98e1713d61b5c8c6401f814217ac14d835b00a60484050829b0b9e17ac03989e901be180c471884911c2249c029819d273a00a46608037003d0a7e2278fd88537014c14d819c82433884090429ba73a2b320f8c4fb293d067666480790b263292029cc771726014c050861301f505ee66b82f117c9033675a829f134d014e0298cba8103)) (q (ReplayFast.packedGroup 6 0x6c441801e80fb2f9407a80bb003601f467d8ccf003e04340ef8a65020b1664652407d81ea02ec03e89dd020a077c2c7801b0b1a007c52941058036099c00f832080fb03d400d9187041201f44a3826714b501f61fd807d00f2041429b80610659048609b880b1eb903d6664801b0b0e165467d8284817702ec59540df800a2cf206ec3e509c902ee5f289dd003602c4a808cd68163001466d40a3800a2b3a04dc00513bd00ce6618005800a00cc051801b013600c4003807319f6005c00287d90162109437e955318e250ac13182e502b602b436d86d3284611ac8ff9513035a19fc71740b18162001404d801b0062001c03980171a6a5d5a058c0b10036026c0038073000a2f940688bfc8163026c07d8006814737fc0334005800a026c00d8031000e028c002809b000e006c0188073002e098c1fb87d9084a554c2ff820f00c228ec16f91bf2a2e02c4ac992a92c5a1afc04382bb0fd211d40eb8231235902c600d809b000e01cc002803104c60fdc212806105be46fcb1692a90352075c15d40a3875a065c05140ad87ee0e4c0cc8145061e3bdcaec8f2c800b0014039829b013700cc60f40058066019c04d816116060b0c019809b02c22f94002801b0bd602b49258d1d134d026e0198067165600cc5f2800500ce006c04d8cfb015a02c40ee82670b0e02ec8c382bd15b902ee00d81dd158a057c65f40b193d200cc5f28005013602b405d91872cb233ec20180b105a25964201801b1272037c6f78587026619dc4f140bb815a33ec5f2800513d25c2c2018339016317ac00d860311c24664a6781ef1bc226c2056c00500662f9400d89a503ba099c5519187182d026e2f5801b0062007c507809b1279001601982c3000a01cc14d8c02800b00cc16180dd058600cc033831f015a001458940ad8682291a002c0ad000a158c0198be50586006c1b58d05148a30142c688fd063102b6019806717ca0b0c00d96f91a960da2002c0330586006c0028cfb003e288a019c033015a02c491089528067006c05681230a7a21244528363106200cc05882b9188d02c609180ad0036173c1b18d6f08062f92019c01b015a08240d78033063a0b0c1b183890162109c99a8ea70246173c2c781370a7a35bca828ccf19f6212c1dd85950a9652b41fe82b7111a0cc40b685490eee17745c140b1815a082405881af00660c742c78ccf273e02ec2ee85331ad259245c140bb8b1e33ec19740b186c60b0c056801b0162173c28e858f2a0a33ec4b440b1815a0d8c01980bb12c502b653280ad0036007c0588d372cb637fc74083d0816302b41b18cd70242048c83d85cf003601cc00f8cfb0bce17f401980f50c06238c475884911565914aea8831026626c462680b10591048666b81230b9e006c00f807307ca33ec2f380f5024226743a584012a822eea091c033159902c605881db03ce06240c1952714d102b619d83090ffe0d8c019833d015a48843f69445199e066c091433d8ffe006c00f87ed01e23c4c19e833e868749244b8433f92ea37d457e433d80361ffc00f87ed01e23c4c064c9c101910c2619d83088337179c1f2801b033627c40ee893e86130b0c01983630036040c00f83090bce33ea184c01b003e2cac00d830903ba2b32184d659067e27a20d4c01b0bfe2922081c33d13f5026653e89750e962ce2019c01b00660c6c1b180990206293c1b6834682071cdc04cc33b006702642fe81c90fb200cc10487370b1e333c3d092350a96014425984b526b619e41a14033813200cc53240cda416007a04cc1a902060d8c00d80cd003e0c24505820903be0262184c01b003e0c22066c1a902060d8c1f2801b230e1fb467d80b70bce0334b7d897516422bf427d86c0819b179c00d820907ca0c740668d1d17c90336066894e83c70b5416d8af083530b0c08181e30352006c00f81c90fb20d24505858f0b32333c58d85f90f4248d4b0f805126350d261b1801b061317ac53283e5071239a45dc8e6b199d06a600d801f0351078e08183fb002e333c2f39187041247841b183e506f22ce4b7d8a0b12ea0c24017807d15fa0d2405381e286f3335c958833e8207040c00b832f8036007c5d7410386c6006c081801f00360d1c532410386c60cbc66791870bce5ba43f683e50036067c05b86030b46238447582c7233222ac41884330702040c4ba82cf15f9040e3ff8c4703de10843d1955b1e4e3aec0b78102867f03d420283e5005e04841bc899c865f006c197801f2e3d0cbe6679187003608241428363067e0f9419785e72dd22cac1bcc01b0c0623ac45588312de22bbc623432fadd2179c00d80b7065e2ce44f48d1d17e90cbe01789d1065e26721b6c7a10bf207243ec8533246a15ec25984b500a20d0c90386792e0a50ea1b5c2c3136d00ce21385fd063a1f6400d801f21be00ca1b4c01b13762c545e28c6910550d9e00d9187003d0d8e1618c7682db05b44f082d5172d05b616d82d7130901ae0b684b500d5043600d810d002e007a1a4c405157d01ae263806a816f101405b4347965639a466740bb97ca02ec5954341adf25c9471487ee867b006c523894f03ba282a18fc01b003e0d0217dc26305c20fcc8f483c912f10b0e1618e2112a50b265558deb187d0b0e9f38296857b006c4ee8acd0b9e3414595429780360a1600f8a64815b006c0564265a3de) (q (ReplayFast.packedGroup 6 0x3a406640f581360fb42e780670bce00cc002801b198627ac0f8828e80c7115417286a70a1e018c45e80d7095d02361d0808c81cf10343ca85051bb9037e01989f6819b001400d8aa5192502ee8e88028814700a48f482e107e6098cb51841d05220f241448e93019600cc0028b3d13d60a3c0f682fb02de3e6a04dc033159902360c59095042d020601980a280fb2abc019c07d06ae00ca03ec03300fa082406680f480fb00a4019820901ea023407a80bb0102026c59580290066082406f801b00fa17a498f88a3124e50fc3c885992d8621c465240df81ce192a04dc08101ea001401980bb00fa037c66c80170a660f941c480050036040c1db88a5111652d40028209035e36c462c830b013502060408cce82070b6c16b898a81eb1cdc01940bb803601f4019838907ca533445189270bd602eca1f87912c321bac20296eb01962ee40b786170052520c62340bb803600cc03e838907ca17ac5dc816f0c2e39a40028ccf18925f24014407d80fa31da04dd61f2d5e583a040c58f006501f667c80288067299403e803301020d9c04d80290036007c86f80672df602ec06e84fb0a0201e458c40dd880e006c6ee8795161902ee07a809b080e00a400d801f21be5bec13183fb01762c0427d80dc8177072405d40f58136019c014801b003e437cb7d8203161a101c01480f700360d0c06ed6a524b102ee0a883931dee0354152409b8052006c00f90df01362c5a040c005006600a400d801f21be2cb2019c36700ce006c03e80810b9a00ccadd8c3f00fa0374019c0810b9a00ca040c0670bce006c04080bb01ea019c040801b2b76064a07ac08101bb00a400d9683003d02ee30181cd11c10206014801b003e019c07b8005010202ec052817f10a201e44e540bb803603dc00286cb15de5bc2052c00518b1020600d801f00520014052808118f10296033801b003e00a48ee8005003631b461a84fb1495026e00d91dd003d020617097b080fb0cec4a380290036007c86f897500ce006c04d95bb0052072400f91dd00fa269c72189b080fb006c014801f21be026c4ba80670036007c014968303ed01ae172823880cf006c00f807319f500a65f2802900ce0c7405887d500fa06bc104806b01ee029420c80810176163c2ca859919f6333c45d80dd0a663294b20944281bb2b1c64e8b8f038614f41f687eb04b6211c9a88c40810302c40358081017700a4052807d04120aac4a940a5816201ac07b807d0052019c052858f19f631dc119931e814b029405d807d041203360ef8104814b1cdc03e406b80fa0824014806701620294066806b13ba03742ee801b06a210442f480f50a7a211c49387e10f22333c299907719ee2c7c65840f580d62b3206ec595035e0c740b3801b02422b1a066c07d016200a4033806b18ee4c7c45288490a7a2b32035c07d041206bc01480cd00d62772066c07d041206bc0148cdd06a235ac9fb86e90786165466280271e29029603e80b10bd200a4033801b019a2b3429e8847124e0292066c029017601f410482ab23de163c4eb40bb800a03cc058801b0bfe20448dd408199ae0dbc566407d94ca006c00f807d214e00a203ec07d016210442f4802900ce0c7400d8081017628f44fb82cf019a173c3bc8c132e9e37bc52a8a130a0204cc09e86db0b3e293205dcc77003603dc00f8cfb0052019c06e88a91192163405886b30bd2104445189270fc21f8c4528849059e001405d8cbb159a173cba78def217615942788133011e20fcb2584b1179a1b6c92240bb81ee0a8467d408180fa02ec532802900ce02c4040801b00e6007c67d85e907ca21044f486db01ea16340fb89c9083e102207ac9c319f5020600d80732cb217a44af8081033e180a05dca3d00e626da040c1c307ca104447088e311d6212445595d5086a0bc4219407d820602ec03e8a65005203d466780b1003617a49ce808111c2249c20c90bf014901f603e810386ce299203ec0bb14ca03dc0868ccf0162006c014806700fa020447588ab01ba31da040c01b0d66020207ad395056902ee19d89dc80d733f41aa4055800a324a014cb2b17ca006c02a8073053601ac05880290676147463b8c1f060a14f442389270b32202ca328521194900a600d85eb00e60a6c05d8029014a0e1460f402986a2173c039829b063629845318e51144e5ef427f892b149a212401440bb80e60a6c05d9277003614f44238595124e1d7205dce51144e297c8c0964480d72b3420785eb038a006c02a807305360c6c0028265016a02c43ea810300d6145c1a88c770676333c60f853307ca22041c4892911462ee4b0c96eb188e05bc0b981710de21bbc06982a7112e0c3405d8b93040a0b3435f943326f502ee00d892720c21e441a8831b016a1b6c1fd951123c20bf4839814b047a04d2035c103016217ac02a807305360c6c05d80f500d6048c1f2884119ad048e2cc8c0a8177099418d80bb00d6166462d410380aa1cdc19d40f58bd601cc066ca63066e289a05dc265066501ae05a806a80ab0154595407d8036033202acbe513ba01f46cf88531092015467d8d8e80ab006c05d807d01ea277405895bb0246163c02a8103146a3af450b412380fa2b3207acbe50246006c00f8cfb00fa03d405d82670b1a02c4add801b003e051436d821b1949051600d8c3f158a3af40ee8c6a8247) (ReplayFast.packedGroup 6 0xe8400b841d27b2176c2b1822b00c238b43728ee700de0b1c125807d2a0e03b415983c504da0ddc1588e4d0f6e1ef432c407d8bda0b143758c7707ca101c8c587e280df176c7738dd32a0e4aa41e2806725d501ae29283610b6a4bb2033d0b11f9d018e1ce819080ab0ed46ef401f8ff2101c3834017805251f460f8017003e018c9ec8c430bb6495c6808f9900aa2eec5e387f517f2263c0a74063800a2f8400fc01f002e00a49ec8c430bb6495c68087f518ee0b3c66d814f188d01569e385db1f3238b48c280a700aa00444cd4055a30e149200fc99d002e007c2ed8f9900aa007c2ed801727b2495c68089b119a21fd40a789ea80ab005c00f8c43137900be0a992eb074206140c781c0802f00bc00b805510124bbc88b861117a216d428983610b122faa02ac00517e6005e0178029002e202497791170c222c6c2da851306c216245974017802e00a402a82cf07ca17bc68e87f50c2213c4a794055805200bc40492ef222e18444e485b50a260d842c489e2805f2f9400b80b707ca00a401780330bda015459c86ed0ff21f8c497888500c238b4579833f055901560688d1d0fea445c5a080f123723c3a019c0291a02336a017c017005225d44f48d0113d61bb43fc9465125e22140308e2d13120324156401797ca005c63b802f00662cac1fa880f236210443ea81c501925044623830b03d65ad45c94033800a0fd44f38b3701a20714a088ba1101646c462989c502a900be5f2801718ee00bc8c383f50fbe00cc8d880f101e646e402a8b3915e60cfc5868d47113d01568dc80c900a900be5f2802f002e31dc01491e3011e4e741fa87d50822018c5908b39165e174427e880d23622c34185940b15e638241354063805e005c63b83f501a200cc8d891b900ab07cc623403398ee00c64068028805f005c63b802907ea25d44f4899d038a20348d889b1113e502c4c44029800a335200fc00513b1006e66c89df0a06329a00bc017192e336a00bcc791a02001463940078f52547a002c063039600a4211801f003600c400282631a7e00cc172800700e60fdca81942b283a0b044109546800b00bc02a8407003e001c033801b000a173c1f4801700d63c6c3ca892b1266377442488ab2e5e03fc21a406b800a00bc02a801700de007c00d8031000e018c6598c44802f015400283e90b9e00bc203801f003600c4003802904c6019c00b8f1b125624cc42488ab2e5e10d404782c7237d005e00f8007003600c40398063196626aa002c01b003e00c40038073002e019c014906d07ee00cc00285ff0b0e20442d98ad480ab00bc00f801b0062001c01480631966019c83680550b9e01ac64780e7186501ae00f801b0062001c014807320da26f202ac01f003600c4003802920da01f2017c01f000e019c2f38073000a02042e7805507d201ac200802e80d7007c00d8031000e018c65980a4805f27ac0178cf080ab007c00d8031000e00a4836805480c7023400d801f0062001c014906d00e6005c033809b0b9e0264172806b01462c5c4ba80dd0a0213ec58d8b2100c65d5a051c01b003e00c40d0802880d7007c0038067003601cc018802920da56ec0358c3303ba26c2035c2e500d60f7c1714099811a006c00f8031000e00a4836803300e6019c2f380a301622c3458b840d013102c600d801f0062001c014906d00e6028c04d808d00ce0014add8c45040201bc4d840a38052006c00f803104c6001c83683f7000a17fc4088db91b7a0a9204dc08d0066026c53e801b003e00c401482e5000e019c01995bb01461b6c72b82e31555028e00d801f000e019cadd803100520b94039803308d601ac555409b806629f4046801b003e00c4003802920da00cc2ff8067000a56ec408956b15550236040801b003e001c0398031005241b400289eb167a0774649401f983e026c00f808d0676166439b80a3194a0c6c2ee851701c9028e1a88077195d02362e7801b0676163c2ca853d1092238c66480b10bd2180c18a853d10922294058931f108e006c18d80290a221154667960f18ee105c17697c7011a1e1c3c18eb1242e2caa046c4772ee5007e00f80b1011a026c2f4802913ba028c67d8ccf01760a5c2ca85990a7a2124452931f194a332463b82ef1016088205dc5cf003602ec29e884911c62f2c30140bb8036285c31f8a708147277401485630b1e1634b8f8a5308aa028c53886a70a1e12bc026829705ca035caa440a38b9e17a4014801b0c7e01bc2828a17148e180c17083f311c2249c78d93dd14690236058801f011a006c1048a5b0ef2253a046c20901bd007e00d801f011a0ecc05d408d8136028c06689dd0036007c00b80670b1a161c00d801f00520234074820303ba03d40318ca481eb006c00f82e5195a3134bab86a70a1e10741d0818b117a07a418b941c81d3006c00f975900c63182046c0670b0e006c01480e9040607740378b3919c2023462a40e98b9e019c2f3802900365d6464785050c06238449381cd1e362c5c0468c32819b028c04d80670b1a006c4ee877900f23262051c0f501360fb42e780670b1a161c2f380290036007c1318017000a339465a89eb08aa018c67885050c06238447188eb2332212445590bb2baa023c09994b9288607e4af287870f06170436a86a3019a105c1d982e107e6473c1f080a3025d033600285ff1022))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc7d28057266248ac3e492ef02390c6624a8ca4862f3f747f880f520a102ae8088ff52029028601485f90f4220042698d8306324c1435583170c120a6c05580a0862f1e844008319260a391c35583172f1a149218cc7a11002376c1e683c307560584128834c862f190440087a1267207cc43391b51f490c562cb8ca486271e6c97143118ad2159c7da430b9f6215ac87b43099f8215ac8ad4305808e02c428697d080df04f4037818685fb049440686ab03720ec417e96411ab221da17ec10d052e060c0d341f38be607ca14bc5db28e90886372821d1d3e061e09a8b38817b02f40c3829704410bbe95f92f8852f061c38d87252215016634080590be61212148c291052d06ce77781b31df10b8e02495b726ae0692156c2e305de0ab217dc26f02ee333217cc4f519490bc658a8177190d0bbe3988c0e85db1304ab442e5889232e41729003207a1cc482342e585ca1c943938ffe85cb4084800903b0e563802171d0011d4640ea170c7210e6244aa16bc5bd0a762c8c00a42cd81aa48bc83f84cb24690b26652874920550b0e034805d0222045c91342bd826e04e45a942779d7e09dc75782791dad09de13b827b213d0ae69958028856f070c76384bd1d910ad62258ca4815b554c05642ad9ffe1c6c802404b80961f42155d6772d190a9e09f90b50f6906660cc957c854b0a94394872320010a96805872720990a8616d809519710a6e2d69786852f255c6a68a9c852327cc4bd421d843a10fc4b7428f9cea15a473742898ad240d2142c4671126119213ad30f0051088e96a827d10c2240c1114273a62a206a135c5db25d610dcae0804703fd099e2f884a084cb4cd40278ea684bb092415f423d93de4db211cc177194508de2eb8e89264108ce9908166846315d4a854221a20a1c548834035806a23ca10dc6692719085e4ed89bd0ff227aa104c5771e8a06d47b542039a9a08dc0498aac806b380c01a95ee8327307409b819284030b4c16d8bc083f357044b640f58cda03d20fbc1b7201d07ce45c860c83e30b6cb7241ed98ce025455841eb87223f1a0f4c3f706261e141a741ad835a32e20f3d0491eca40ca0efcf8f036a405a0eec5ad116d076e3fc8ae083af1a2c89041d388421eb20e6c5670ad23f320e1d113224a12fc76541ad997a1bb45ea41a985f20c445e441a187b60cd20cfc5af1efd066e7d292f8832f20049d24193983a04ec5694191873e39320c7c4070fe5062e036808c831317d4416418387ea3b920c0c5330a7605a20bfc78b2bdd01f603e880d191d05e60888ea682c30eac3e8415fa2be1c9c8ac415ba6562f920aac97d0a3e2dca0a9c80d1ccd04be09785c682a304bc1f0414f85ce2f920a2ce85036e3b2a0a1cd0b0b6e4bca09fc6212c1504f65d38cf10d86330a09ace091641048e5468d5b158504860bb81791615047e1ec80d5069904366218028817b02f40c387210e6245ca082c4ad1abd040e2559284800b06dc00240ffa45a039207ac35f0ec624543cb8001123a21cc95140e98ad240ba073cc4300750016002811e81cb00142ce40df800a142a06ec0050a110336002859a817700145b840b387de074a052cd7b0ad2391204dd68105be02cc05d809b014a0f1416f86e704560e7c03b86ab008e39ec03c80d90199026e16f80b32d0202ec06e809b04a20a5206ec0b301765a0416f80a5078a0374382827524290376373968105be02cc06e8295245e42742248e231931037605d86190dcd033611592dd083a001c91c40bb85be02ccb40841d1c161bdc0c080b78db25a82059c0b712e602ccb0b86e6816f1b9c058c083021659aa052c2632d36472201dc5db235600ea051c5f31069026e322937681331aac29240818bb650b203ec00519a501beade962880d717644c9406793ba00ee63b8017199e00a42ed80210076529ca52908b2d2e0f0c8eb81432a0d00ee00b8ccf0052176c97c806700d600ec595406b8a6601f201dc021172600a46808017199e17cc0338835131a00842ed860d03561fd471288a323320b5460f8cc9188e336c79296291a06097412f803b027d019e0108017199e00a42f985db0c1a1fd497c84f116562e4c20282d52a1a229c41c8cbb012e0422031c4d9211100be1fd92a5065a0a42010c017199e461c01485f30bb64be4716860d001e0044404899b0a49005e002801728fa335200bcc1f0052005ca3980291a02005c2b180211012020401782eb076a1aa402a96550ed22262017c021010200a4404801707420bac11586a92caa0152010c0291a02176c017802124ae018c8c38c7700de019c035407d8bb6054c139948c80cf1fe403e8c4480c700a403380218052018c8c3801700421fd40178d01013231dc035c06b0146311a04cc06f18f1018e1da80290fea00bc2b1808100f2230c04c90430136018c372806b0146311461c8b63187e3134361844b2045028e76681e3029d02660a9948d2c56026204dc029010200bc6808c93002e01b4046806e81334bac0e09747035901be4f58ba705aa01ba046c5f71f75020601480611c5901f67668b3880df316424e8b3c80d726c42ea897480c731842c48c80805f00a4017801727b2158c031402f805200bc033c07927f900be0148067005e01e403540678052005c2b1806f27b2018e03192eb23ae0f14033406f805201e482180330fea) (ReplayFast.packedGroup 6 0x34c17a813f03b2485408a82e9199a094c80b40e1858e0ecc1db88a5006e10140e2870f05ea10342a081150dca105c80a8dab20aa1efc3e387c50032411c82887630502097c070865f0c6621d446780cc81c30c2408d903c81a7065c2064037881a065c20694d303b2045460d81d9021e0ecc08a8b350052034c01b941b1661034e01481d9022a506c6744037858e0ecc17a8029081a534c0d585d7067605ec2f8818f076e228c49394650cca4664b14817302e20714b278267114a21e412d803701a61bbc186820501c258cc04781e10266086431c88ef122e1852208c19707a1103603b811503b2331418a833a83b300a4a0d8411081a0bfc63b80290676043c17a82c71656176c78285d70bb21724b8888a510922b34aed81d8882f32ec3618b92881b00a42f9811b0c15003e77f854d0c421034007848083b307645cc809d197d104666b80a105fe103e63b87f919b5100ea2a802887ab3d94807430384a6404a08ac30302290466a0d8028822b103c01481152626046420782f507aa1b9419d840302ee158c0878f8d1b2242c480a81b71ead04661ea811908060cec17a83b3027a048cbaf8b9310a6466442488a327e60a0c65c43d585ea103c08c84e30676100c16383b32ebe3c148cc88a32e220f5466d41f783ee3d4208cc0290bea200430783b305ea103c37281190ac6043c19d81af0052134c0d38197080605dc16384111f19046601485db26260464a104411aebe214c4248f0502464194aee83871899103e19d840305fe0bd401482c718ee06acbaf906523320e1c1c488a317fe30745ab84d3050630b2201c10f16550bb63fc8b3c832f065c01442b7a4561ef42bd415ba3a64754ac88b448227102c8a1410f8606056c087807314c5043e087815b00d632e408982c7056e0ecc2798af7147d043e014841f021e4d52035c06b00510ade0ad82f51721044e181811302b62b2a089c02902264f1a0adc02902b6046c98741c383860bb415b415b80e6299408d80290bee4bb41d98cdb0ff2103c15c870f01e6056c20182f5058e01ac9e386e51e0a10d482788a502462124aee8cc8881f056c3878336881b188c22f84b88247048c54586c315890ece17f8c7687532b5409b8139984a04e455142bd857a2a2a1d3c3a70c0e0ecc1d444099d320d8474e4339881210348108339205d103671b83432039012e2d585ad0095102e1b0833d22ad1026816901f067e40ea1fec355128d0fde2ec92568563132c2a640d985be0e7c37382b104560364b368e7b0d361b721bbc37706df0d841b743f587864d621f7c5671ff90fb628c802881bb199c39080dc84ff17ccbb840fd87d603f4071c0e304fd0fae1f5856b0ace3bea1f5cf370ad23bf21f3c3e71daa0cf476943e7868e0d8476743179da20d8476e421384260702169c3172029084eaf797351e21005e00b8cce83d328ac63f40e780f201b407380290bee01f46e886a924820e8423285d71f31039e014818d00fa01e4404839c80fb03dc0c583e7131e00a416380e703d2333c03e8197031600a42fb83e701ee0b1c073898f03d2333c03e84272a8a4f6474083b50426096414a9345115d084e0c583e700520b1c07b898f01ce07a4667807d076a308c2fb84272a8a46fc109825110021eca0f4d4a5294e580cb4b83c3079e07a4687929283d352941e983cf294e06342fb80472b2a00541f08079011646fc1cc81d100b501f60c58ab703d20fac169807c87d7062c1f38bc683d3158c0c583e701ee263c01482c727b20ed41f692570c22083c0f485d907d650a4ad543eda4ae1764308907d27b20ed41f6869501321eca1f6c3b524ae176430883eb81321f421f3d46d00510f8e01583a08317062c0144363876a299206ec0dd06c50f8604192a9249a03ba1edc02b08ce0f5e310936c85370a6c84740dda5160372027c0f101de013c22943658b8a0d949a543a987524082089c0290bb617dc08c81131291075e318856903ad0f563fc8cd687a333ac64487f919cd0f0663e975d20ad0efe2ed80172672333a056c41d01590ef69978362877714346774221818e0882144c2891f210e861d0902f067a40821d9c3610612407a1d4c31920750e9e815836120990e96015828487430d1c1b0901c873b4ce41ccc5ad1f4a49ec84743939e120cf478343918ad63e2a1c1c38f0be60e0c24184a303b90e3e2f986110c1a128cac143859d1a15a476a43838be615f427085ad0c190dfe015846506f3175cb3e419b8be6077440c819a86ef439419e90f086df0d1c87040e981d23e2a1b6d0b9067a42da1b5c4870d19037e24380de81bb121c06e4369890e1142066c48701990d9e243847286c7121c2384361893232921abc4f719490d562818ca486a3164465243498b1232921a3c49319490d0e2488ca48683123c652433f891a329219ec48b19490ce62448ca48613126c65242738d0e32920e6c1cd06110686331827282ab0f740d040bb82aa02ea003c41d000d0cde8dc8cda866b125c28342838ff20a0a033c42b00cd0cce0858d92843700f410d40e781ee039a05bc2f7016d00ee07b803a86630bd465b42b18c560ac2197c5730edd047e1e5811e820719240814321a5ae00a20adc15b00510c7e2ed92eb004e24820b1c01102c50c6e63e92f0823b032419f40a180523984320880101421e84a2a9339261e)) (q (ReplayFast.packedGroup 6 0x14fc969410d805216c42dc83df0b8616fc30680d30fb20fb4532851b021904de014811f0b7216c430683df0b8616fc06983ed07a62d1c28d80c3086e0794a849507060e58acba39355026e00a41e993550b720f7c2e185bf0b62183406983ed0fba0f743ed87d907b201e425184a9048a55f4162855723a61c0c3db81910d1e05360d1822c826f00a42dc85b10c1a0f7c2e185bf01a6030c06a83d928fa0d3c0a687b703461e04251822c823f00a42dc85b10c1a0f7c2e185bf01a60fb43ed87dd168e146c06186a3086e03541ec825900f2128c2548065023e5424108957d069e1e243db81370ae908463ee85b90b6216fc2ab87b72c6a04de2bd822f199e263c4a5411f8052170c1ef85bf0b7216c43068b4714ca030c21b81e5005a034c28d83ed01aa0f741e987d90526029c2c296ad05de14fc969962d021b1e0466782110219030e01485b907be170c2df85b10c1a034c03c80290b720f7c2e185bf0b62183406980d507b2030c2518137023e0d3c01382ab24ce15f413143058f6e38ba155c0d507b21e2c1a741378756030e01485c307be16fc2dc85b10c1a2d1c53280d30a360fb43ed84a309520aacaf2813701865b2c69c8d4f1b66150c1958c18818700a42dc83df0b8616fc2d8860d01a6128c5a38a650a3603541ee83d305320a4cb3b830504a64d547a195c304fe030a09bc6e51b5a26bc09181371a9d0aae0148a650b7216c406a83dd07be0f4c2df82ab02ce59040139379002604941cd829916aa333c108821d030e3452131c7b7045b38bc667421182ee359a0ddd22b26b504be322864d0f9d021e1968410805f0fec0178087025e00a440486a92b3e1e6c1ae94bc825f00a4043809b045a08ac108941900420fec46985db086e02fe01485f3241e0ee2043c09b005e00a41158dd5045e091c1248420805f00a48c2809b045e08ac017841d010e04bc3da862b0d2a0fec05f823f2f4104be01483fb0bb607243ec85f5025e06ea043c09b07f61044043823f2a2d00be04d80a1005217cc117822d05be0844a0c83fb04c6234c2ed81c9047e49cca8b802f0a764854043976f2c591076014841d013608b41fd9419049208fc3e792732a2e193405380bf0dbe18ac1df96ca883b091c04d43eba84a00a21dcc1810afd026e16f809a82b73e0c2b4900e813700a41fd941904c6234c2ed81e52c2e0aec2128029083a234ca0c83fb0bb60794b0b82bf01ae461c0ad9517049e026a0adc0292d5a379439e8610813700a41fd85db03ca02e40539419004210dc20e809b07d60ee403d92070d564bbc0ad43b9808e109c35483b90841109e66788b11c5d035e02680d6884300a440493b681fb03f4071873113b51076014809b07d6506401085db0be6106c01381810afa24b497c441b80520feca1243eb8052506401083fb11a6176c68695c285ff0d4466741c7999e069c17f81cd1ae20fac31b95ad11ee23d442f87091b32071c86382f98ad63eb2176cb1705da2ce212fc25f05f22732022c661008910468c28028881b013402484e08817002c004802514490efe51280250b0a031214bc18d28250a3604a8e8683073e0418d8f4a811700a40c1808a821b03cc078826f03be0494171408b852e333c014808b14ca478c047828d06020b1c08681a705ce053c08083b101e609bc0ef410181a20404aa64297852e00a2045c02901ee022a04dd1870135022e40683be8107022c04191f887e3193c21e43958202340a0a6c7dd07ba0f7c1e583951c9605321cdc53b211d0be617c825f13b50dd68d88445048a0dd21b5c341201d0c3e4c78376849b0e6c40683f10f160c3c78b87d3049a0d3a1add3f106b61572033d47d00cd037e38d865d01be23441b544059a9a2e14049c09315810b3e1678dd500510b3e0148805059d0a060248280859f102c0508ccf0bde00a4206851309e231dc202841117aa03441678df2882300a4205840d0142333c63b8411152e56144239199299e134c5d9441189e203441678439159910361d989dc881700a48d280a1077b299466783ed06a10ede87c833f21d90ece28f8028808b01141de43659ede0cf47b6433b86760c641b090fa8677438c18490e481b3036404d4311a1b6459487c430d8a9e420a185c30b0f7e0bfa185d0db0ad23eba17fc31106150bd613b8b9685df176c1e983cb16aa10da0d2d28d1231030e061967703490ba61a3833d20024e5c7fd42818bae01ec5db8f2283333a3c0da8eca82cb004c0058533030205941fc819884f709ec2568e5304b509ee72980770225099e920936d0c420bba089c40b02260d1c897425f86aa0d5c65c425ba0460cf48184219a18a44ec10d8f34840b1c5c8b1833d22990766876833d21f10716261827b003a20ba0d5d15f067a45220c7d0e7067a43ca0bdd1eb219105ce87a833d21d105c6045808309d9046e86c833d21b50456954921d09d9043e1fa860081c319b41b240d38fea181c48540b59ffe0d047fe40378052506c206819705d20b1c087811503b20bfc01b82f507663c1459a83d1086a228c4938b3319ce33aca348bee806f076408a82f5173a0bd41d98029081a534c0d581d9022a0cec08780370712065ca0d8b0505d230a460e8e95175500de20681d9022a0bfc01b8119082100de20694d303b2045460d81d9022a043c59980370e1e00a407080b51bae) (q (ReplayFast.packedGroup 6 0x34c0708f65025d03862b1910d218244542b8876301c23eda0bdc6a50d36092412b825100fa01e4030806d043605ec7b2910c84371aa403e807900e6078e20e81910a4905ee2ba83090ac607943de81bb18c600540e780d30a7218b41368e53025f424c86180f5226501f603c80730ac604bc0cf823b093601f418c825104ae092435487bd0f86097c89f910f1fb2431407a913c80fb08ec03c819f025e126c03981e300f20c24108812f04760d3c03e821b04aa09447ec8643207a3ffc0bd87c32bc1086e11d82198fea0e9a0f1c2df04bd070e16f823a834b0d8488640ff80621f42072c0e5067a0d847bc40e59eee0d1c7ba40b183c62c52048c347221901f603e8079056a098203ec07909760ca40d7835700fa09447ec901f056a02441388d9910c6487c2b180e4812301e424a812f00e612ec194835700fa0954128901f056a3f642b181af018e0a7c07f8d9880fb01e41ab84bb0652018403e8091266210a2048c07909760ca41ab807d00c244dc19e933122a101f603c835709760ca44c6812f092a0a6403e808901620c5c1208d4d012a025c2148361242249ec89d9139218a44fc38881c3049e092c887875b012101f603c835709760ca4039807d1fb2069410c921108520cf48a8421989760d84120916921a63cec063821b04e21c2a0d2d13b227244dc2149211034a086203ec07906ae12ec194823f04961d6c15f82a3017a2fa415a8f3521c601f440f429980f201840368309002a305492f41c38e223f6414c829507e6094c17b8ab3038630dc6224429868e0d84896417d885205f2264ccd92af62ca2263cf052bf50fc60c881cf238d06fe1f4971082d706e40df830900e6009c92681fb09de5a5c0b5412f884e04bc0dc819104760b7c38281dd061215f403c936c825f08ec09787c3069e109c0c883f1063308ec3fa842700f20e9a097c12f076a109c0c8823b06a60b7c10786e4825f0c2411d81dd025e1ef47b2857a825f0d3c213819104760fc43fa83a704760b7c1da81c1084e06441a783f1095e15e43e7812f2929053618c834102990c66887833d2231063e0c78341063243820c7d0ef067a438a0b9c173031e1c4c0ec44c582261ca4393915d067a451a061c361018512fe79783611e55020e25b853303720de2014c08300510936126802880cf019c014426784ce00a225eceb70051034e069802885030a0401444b9a62600a21d3c3a700510e3e1c78028874b0e940144383870600a21ccc39900510e761ce8028896f5e24014429b853600a2259d08f00510eee1dd802886f30de4014437f86fe00a206dc0db005109fe13f80288313062401443f787ee00a2027c04f0051084e109802889631b8c014405980b200a217ec2fd0051028e0518028863f0c7c01442e385c600a20bfc17f005110b6216802889433da4014419b833600a224ed1f50051126e46b802889333c440144497907a00a20f9c1f300510a161428028892b14bc0144035806a00a2119c233005108de11b802884d709ac01444939af200a2248cf210051054e0a980288287050c014448f915e00a20eec1dd0051067e0cf8028891b365c014448b9e7200a2040c08100511226a1e8028811b0234014403b807600a2243d4810051120e448802888fb3e64014447ba12e00a223ccb47005111de4c8802888e7445c0144471a84200a2237c91b005111ae41a802883eb07d401444619ba200a222fcd8b005111666e0802888a7134c01444518d2600a2227c9130051112e5a080288893346401444479aca00a2221d135005110fe9768028887b114c0144437a53200a2219d2c3005110c69d58028885f51c40144427a5f200a2212d1d7005110869aa8028883b4ce401443dfa64200a21eed44900510f6e9fe802887b34f6401443bfa69e00a21dcd40d00510e6ea0c802886d74f6c014435da5d600a21a7d2fb005107fe0ff8028865b4acc014432ba5de00a2184c5f300510bbe2eb802885cb17d401442df901200a2160c5f700510aee28d80288557145401442938a2600a2131c50d0051090e400802884771844014422f8c1a00a2108c60b005107963038028838f181401441a38bb600a20c8c5d90051053618c910c826f04dc816833d203d04de1a083192039047e014860508fe0dac808410d81aa40b4184902e81ab0d041a3903a818700a428a80371ca60f6c873871121d102fe8b7834122c502968238e9d0986408204ec09d12b500b627482e4804300a42dc85b10c1a170c1ef85bf168e034c1f6851b0042030c21b81e5005a0434a83962b2e8e02944068307131e3652052c02907a64d542e183df0b7e16e42d8860d01a60fb43ee83dd0fb61f64052824300f20b143df83ab073e35cc05f814c814b0aec16091d32529008608680c300420eac0174021805216c4061843703ca00b405382ef0b860f7c2df85b90c1a2d1c069851b004204341f680290b7216c430682530fb20e7c1d587bf0fb61f7435180f101e609c401680d507ba0f7c2dc85b10b7e0a4c38293790d7a4b4c37c84830476333c24280a51c1a19740e3410d8052030c2dc83df0b8616fc2d8860d01a6146c1f68b4707a61f64086979705e60b9c04586e501e62dd43e08e64821b00a41e985b90b6218342e183df0b7e2d1c069851b018610dc0f2802d023e04dc01082df014e551403283bf021a) (ReplayFast.packedGroup 6 0xaac1d993768187030c13d83b90e4e0aec01b817d06dd030e1dc82bb006e030c388872706c243a2061c3b90576044c10d80c2839f1cbc38c910b09ae43a419f936d21e906968a6833f22c506861d981a123a618841dc82ab057600dc35281a500d205ac194811306ee1c5c39380e1067a45120d2c2ab05760ca435281cf076606848e981d283430ecc0d08243022e00dc17287f1079e0f0cb5181cf05761a941dc82ab0dca06920e9c3b9057600dc0e8ceb30591073e310816a834b0ca42628172834305f40d082bb0d4a0e820d0c2ab05760ca20cac19723a505e61d982b902f203ca0bec2bb274d05ee784833f1e1905c61a38d9c82d70aec9b6415f85de0b0415582bb022207ec08482e3001a119c70d41558c4e1884a7481d3241d04be01b811104b904b6069822e813f027c56741158e7e1b92084d0b11332009c20f81951aed03ee49697d1001a0c7a034c2df00d102ce63e927e80fb01f40d2409187361b92034c0690e0a4db4707813680d3149435f803708ea024407d81090dca045c039811100920b8c059806905ad02ce048811101f601cc35f803708ea0424171811703ca02cc0e386e501a609fc0aa86b52b861b7c0ff96a28213071c009812d292e034a07dc091016601cc4808a6501f60e843e38f4281f702440398901022e02cc01b86e507360e8401381e50f8e1f0c1288bd306b6059a059c70526d90246382936d0166024419c40b380d245fa048c64500d2119c09b408386120bbc5db40678ff231da031c05b08da0c240c8846b045e018c3fa8533163e12dc228803f00cd018e041803100c501f6048833d2221018e03e805b08da020c03180b18b021ef41d0407d80fa020a048c46d067e0242041c07303c608ea03ec05b08da018c1d08249037a158c3de87c3003201f412a8251025e046a03ec30900e6016c236806307421ef42bd81dd0a4a06e43e185430fea06340b796b701422c94352869b0c5a01f4375957b199501f672a816d190101b640f8f0280c7016c0158103065250c4234907f0322109c03183470c5e02848e984bb1fb6411c74e904904fa4b54357886112061b32033c309182a15cc1f84061806208ba02dc30900c20644230822f0062016a030c03d00f201b4233846507ae020a02dc03d00e601e403094bb00fa040c1da805b00cd01f61a784030a661494265847880cf00f403c898d00c201b41848073065211a483f81910c42109c2458063099600fc631801514d21d7c183887c80b701f40308073243a02c4033805a81630ed4030803d297601e4036830903720e940c88427045e034c299832f020623b43e7405b861201cc03e80f1053a018490e806d07c2032c1da80a1007a52ec03c81af0732066c1ce81c109162404166852501a641e401f853300b6040c234831d23821f3c31791d30f2249ec059824504ee3ff407089db01624f045d240e182be1c7438b9156816702cc07d827301c244747e1926f219903ee865915922365c9c7e040e184e61c4488f90cf24de3f12059d02f1fd6403c0d08f8680fb018401e94bb00f201b41848073031a529426d94a703360f0c29983e1059a23b4212816b076a565201ec07900c201b4184807300fa038401e9395249a0634a5294a706260e641e183e101de11f4212852502e202cc3d2927b0dba07cc18740b3807a529c039806d249a018403c818d073201f4a5283c307c210949ca80a109160f4c4c68c0103a20ed4aca80e109e2089412c89dd058e032c66d8c77159a0fa441495fa813f1bb454b403d876a0284070807d09e201e44c6806100da0c2403981af028e05ec0c88461091600fc04f823f01f6073c1d0933124f648449b687cf0c5218840be878f022a0c7454981bb002a29a448683f1096a3e8c3448571011e070409982c7003206ec084803d106e2b7c5d288490165073e07d823f00c205ec03c807d01c2051c050830908c20644245803f013e0ed4278898d00da01cc0d781cf266249ec908936d0f9e18a4310817d0f1e045418e8a93002a29a41f885712aee07040478133044a096416380190376042401e88371072212445384c7156602cc5b541cf80f203841d0417d861211840c884cd18c600540e783f10a7215c409f81c12d964704952817c847f03840a3807300cd06960d2911a80cf00ec03389b6844b0c243e782870696016a0bdc0e1076a01e40bd82df073a1f442bc83a082f705ec03e421b86c21c748a44147876a01e4184807308ee4e8c01883bf05e6053c20e87d103221e940a380c7260206ec110840901a202120a3c0790741027e184853301b6051c04f41f386120644117824b04a6565414b818d02d61edc2c041bb9e0e0d84786403d837600f41818361201906ee7f88fef0e223fca0bdc07900e6149207ac7b90f8607ca070c25707aa0384124825101ea0a747b28fd703763fac0bd801883771ee4bc9903482f7158c3c8835f0cda0894437889b0f2e1d8c0f987c3206903d6352869b0aea09541df86a90492094403e807900c201b41848563043607943de87c3037600646318015039e034c29c862d025e05ec1368e531fd63f5c07a903482f701cc4c7853900f21b74292412f9fa23f9c07a900681c303843dc87c31eca07ca01ec03d24d903860708f65226103860bd821b04aa1afc23a824904ae094403e807900c20c242b187bd0376)))) (q (q (ReplayFast.packedGroup 6 0x5e6c03d81fb00220b8a088c6a900120b0414983ed05be0f7c08883290741044616f800905820f7c1f6810b0222044c16e875926e60584b65411380120b041f68055007a0dac7d488888223002416083ed213a5d34998402187960082004c055007a0fb4088800900f6012408940098012015401e83ed143a0bac0888d3b2612044e1cc81f4822301541de40c985fe2992035cb1312e20b54576400996560b3c66d806b001213c406483fb1382215c0478424819301ac2f882cf27de09a427880b7138237ca05bc0b702822daa05bc2d505962efa035c03d13b90026004806b007a0322035c06b007a25c2035c3ed00aa2994004803d06a20c54035803505be100a004c03d01e20a4c1f680b71a5634a40048f65037502de05b8111007a01541498a6507da045c0418328816f044c047811105260fb40158467016e101208bc35113ad044e01e80f100aa0a4c1f68bd91ce1044601e80f107da1aa40bd8f06821718a48d9831282134a8c17c40f58fea08ea077cce315be372464840e19d2e404c80883352019035677981b71e6502ee79881b71de1029606691e706d1015619586a9076a0b7c0e182930fa60154015942680ab015492083a0813b00f410189cd013a02ea02ac30905be0f7c16f842d065602947208054814b1aa4195805b08da0e8200fccd7197613f44ee401b805603840c8823b084e12840188ccf04ce007c05281bd003640b406a8567097a006200dc047002e006a052c0470322109c00b823b199e00c42508e2f097a1efc05280ef0037006c66b40ef8ad240b200fc04700f603bc024979880370644196847106aa011c00d8971136e257c2f687f907d256ec42089ab132a5a0c4db801f130503be1fe8a6281c300ac19484670c420d3c1be8ccf008e08ec0ee82df06fe097cb289798818b1cfc062835c818704846288175166102d605a83d0817f07ec0fe84232c0502d6532817705d902967c38f8b06863e22048c139063a04ec1d4406b97be275a01ac5451649003e17580ee80132424184800f050a002c00484810c76188423185510069003e007926080bb00f411d404781224904023803d0219011e02e93970322040c01e80470ce202fc238921523aa2604085804700ba4e5c05f803d032211c48ea80a501e6095c0358091216242bc01b965d2b2238bc023805d272e02fc052907904ae00f40c8847123aa024403590b101e600dcb2e9591049219c41288003242a0cc48578019016a0b4c13c8b92817f00f4061404780ba4e5c0358091014a42c40c890af00e6092401e803708e2046453280e1008e0afc0848ccd17da10cc5f880f517861fe405f410980e60d4453240f58f7a1f1c1bd8bef03ae2efc1c38bb2808f01cc532805d012242bc081803d008e08ec21f87c7023e06d47c483411f0d0386039811914ca00f402e9397032211c40358091014a42c4857829d04761ef43e380f481871d0c11d40a580ba040c9cb80a50b6a4dc401e87c30475029602e8489272d024602e8309012212241944091807a0d3a02ec03d026e4dbc01e83390476086401e82110612490201ec03d05de045c15583b3057600dc088805d08da48447b2816b009a490411e8e5324f6016c32d86210e0a0c24299931d163e0de40aa84670186024405281ac8123441c77091451e7e435c0e2917280bb0aac02e9397006e240415d83b901225a64070834723b5024602e82bb055600ac23383b3032a00f202ec2bb0742017401e82ef076609240488671032e1f0c35291d501e6155cbc58eb10a6e0b0a048c3b3007a017404887c700e629940e38111006e0afc0cb87bd0f86157408480f583be38bc6664091838e14cc51b82b680bb0ee415d803700ba05cc02e803d0806045c15583b3006e1c1404880f50c8a06ac316807304ae04bc0cb82370d6e29940af86e5026642c48df81df039e0bec0c140f5806e0aec1dc81d100bb017401e82ab076609ec3828197242901761dc8037054a03d40bc86bf007a100c08b803700ba01cc12882371ac20a5421b8b9d25b21ee471740f58d7e0ee415d803702e500f603982bb007a0ecc0d28117055600dc07a81c903460d7421284b92afa49740888249063e0fd4094844b025903d60d281a10226045c07a81671f3e0aec0d281a102260aac23183b9082e09ea07aca6503a60aec01e81a50756045c0d081131f3e05f41558463006e09ec12883531aba03d45ce858b1731074e0d28a6502fa0aec01e81a102260aac2318117006e09ec12882951aba0af47a7833d1ea106ae15583b3280106961d982ab03561c140b582bb006e069401e82bb07660aac0d581a108c601a4382816b0492094408881170d0a073c0f383931d423f7c7f990272049073e1dc82bb0e3e40e419e902a835700f47b2803d0d0a0aec15581a108c60ee40d581cf03ce1c5c81841cf84b61c5c19e902483570aec1558037034b0ba47fe417382e606940e7871f0355073e8b0833d229506963948204807b0aec0e9921108da073c0d282ab0342118c08b803703e6441476190e502d642f426186790222490401e84bf220e08f453282a9062a2f5a0f9c1d3039e06941dc817d23b5074e15d82ab0342118c1d041cf806e068408983b91d66069415d82ab00d241320d2c2bb0556068423183b9076600dc06186bf00d21c1408981cf02d60edc38e81a48227) (q (ReplayFast.packedGroup 6 0x2f3c6b08543171d03f6004813f26d903ee026807700ea1fd401f80090a4a0ed41d587bf0f8a014403b80fa80a30644184853308de01441f882291705038603b80e113b503be6728ce10ff2320203fc3b501921f1c11d807580ea012a02ec1b71dd9005603880650029011e62b838701dd009e01384a30475009e07e807f047601747ca802704a6093c12381af0592394c02697d1209a3fdc8058fe520b235447524027835e01fc11d804700ba0414013892d059104160828f9480ff3e5403f80fd04ae041680d81b11eb903f60398a6480ff041453282571f2a06d480d405d808e08ec02e80fc802318bc0048f95062a06d40088253052a01fc1a3811105e901fe77191751e8242b4884807f04fa03e41054111868e09cc76d90d1214a458496a822310ba458c3848da526b903f6459800907b60644117830901f9040e01b8a6481fb03dc667401b8046198431a92711f3a23dc18e91f300360da4012c58b199d00360068025063d03865d282d5192101de03b804681bb06cc0db81b51dd102660e484d9084a0d741fc82b1033901d60c8841c80d703f40e640298052467a030c19100c1018eb18936680b71b940638135043a3a3a00dc1810965001603c800509e201ac0d7801b09e20cea002c079000a01ac02a806324820382002c3b500d6041402d80dd21f600141a3802b08ce43bc310837c80b701ac082805b074a11b41bb406b80ea01540358ccf00c6040c04c8ffe820701540318075003d01ae08f806b02320442035c3b5020a046c081939700d609447e88fff1e963fe448084d9064a0a546b08b508237047c2b190af076a041401b8349023643842b390eb0f7a1ee40ec844f229e31ba08dc11f067a158c857810506ca0ed408d81af04920db41288fd1064a371c431889507160e341af83110f7a43da08fc4ad0ac642bc11d87bd07de006208cc4f1035e12ac00d411189e201d402a825f031e018c8574005a1c643ec86e80051ee104160dc807380f201ca051c3e9037e57ec59d407380e611b402d924080e701cc02a80a30a4a018c667805d020a1ef4717410580e60154051852500c6333c71783b5038201740398055014614940318ccf03ca071c3fa803f074203a40b884cb0b8e0ac4a2e40a380ba06bc05187bd00360ce2051c19b0459017603c805d032208bc17280a319b503de07b90388147028c9208ccf020a022481c4105811203de2b48f94811300dc033c05500ce335a02ec23b00ba0222051c05b083a11b46424037806e10ca027c01f0322084201bc07901ee00dc0519241074203dc1d7865300621f4a01bc0f7075e013c01b87a701fd00de05180f701ba49041d08021077e00ac23484cb00d604140e58036820b0efc07b82e700e60efc08280a32482047478483471e1900de0c882c1086210641fb85c7006e10ec0a8404f81ee03740c880730146013c1df83af08f6041401893b7045e371408885b50f6606141ba80490372244406d9075235104461e783c7085d041617380f081ef09541df40dd80e6022602a8524809f01cc02a8189032201e42924037806e0224157804e819b105c66b40a380aa028c023803103c610ca051c0a3019a4e5402a8063075e037401887d30746051a06ec05b08da0c24177853308064ef425b81b925cd027e04f8aca819b0efc082843280d701e40ac8055008e033406e87f5048600c41d695930f1605fc0e0824b041e28448e6816f009203dc0c5821323421bac07084c900d60c8c4ef82d9172903de023898f01c33ff41a3900081bb0bbc6e1822e819b0944ac9407580ea011a061c23911cd017e16f803c80870cac920804280a70cac004830908b210b4194804302163d949b6927b0c4205844fe4043865600243548338807b002411d400f80a600f40888011035e3d0c013805f001e158c0ad892d022d003e7c1800f095a128c809900f00861984066400f83ba4044667801f0612109c2be870f034622cc02684a50e6621dc070801314f2003cb3f405f9f06014c08880110b16046425684a90946404c806900f008619841b388c111f649c2029c077002100f608f803d04760b7c00882ef023e00f41a78117202200dc7fc8f831e861234172823b00be0cb407b854102220c8402980dd0242403c7b280d723fe0b841bd80c282430064021866b019b0d9c45f921f0199037680887f52402403c02180dd202e346c3de9015015632e41788ad909822cd46fb41179f06056c2b58f651c2a045a029cf83007a0d3c0cf82ef199e481c0ad856b02ae014a08fc11100220464251815b096e333a08cd0110656007a088c0110146098c0888455199e3e0c0ad856b1eca045e82580188223004423580a30582333c2c58b2502ee3e0a008c11103220d4402381af199e0c2410880831e86009c9b3892d002258c48078921067a1df2088c351008e06bc0888083199d0446194804b008e06bc0a6804d26ce3d0a048c0911cfd027620a91948097002401e85248013012c00482df088501f613580272ca25e6c1b5404b87da015401e81110eaa0c043ab825304960bac17b888900aa00f41f6829317b200241608a650e1e08bc0fd842103fe0bbc0249651079a107c194807b069a3c8c025927b07ce01f404e83890521024e65d80951599021604281171a9a024a08bc0851a9a2e2a088c3ed00aa044406441138582) (ReplayFast.packedGroup 6 0x8a008c41300021794008801318ee006401391b6803301dc0098c7705b600441848ccf2b76104c00080170bca2a9c00c80279146008e8cc801b801207ba00cc0770612005c2dc9711098e0f940568a9e8027000402a8cd68023019c000400982de01ca001c1a91e1d000600480010006002c18485ab0b6a385425180110aae03d43e280268007004c000800900b2299418482c10b6e16ac2da92411c2a128c195904b275e155c2ac8eab0c4e42c41bd80030776050c26f961d05160962001c07706120b0400140139eca0022008c30905821682000c0090022000418492411eca3854251904b2699000603b801100be002402c8a6506120b04000808102920d146f892411eca3854251804d209623741bd8003803e030c7c4400180ee004402f800900b229941848ccf0582000463e81a700ae37c492a91cd1b22499c22684850786189c34c8e1509461b3c0f5824b2c2a0f04016400180ee0c7402c8309058249047b28e150946412c9d7823b0032196c3e283911e86045c1a588772512000c31b95ad11ee23d442f8709041a000401181088023002453283090022006c0b380131e86490425187c50475004e00880090612015c009401b80ee006c1f583c7078616ac0f0873f0022017c004805906120b049208f6501ae128cb0b823b058a0c1c42d401b8022002418486f90027121431492e08023017c00483090582004c00d86f925b21214900847f0c42189c34c87cf0f924a0c0e380110b0632aa00dc009061216ac2da83eb03c20f1400d813124823d9470a84a3009a02a482580110f9d006e00483090582006a009c00914ca0c2416081670026006e0d392551afa4732009c07700be016418482c11e8649047b280d71c2a128c008854304a600a415682bf1bf22fa2004c0390612333c00981c701ee002400d804314c9004e01c8309199e004c182823a802701dc00d803914ca0c2466782c105ca0114195823b1c5e5e6414487bf0f7a007c7a1815b01d212bc22d84570026059c0b491872512049c10f8003064e307438d81df08963f3c458401380ee011411d8309199e00e471787bd00360cac3df8a651e86116cbcc801f00ca0a24074863309760b0417288dd10ee004c94481271ebe030422f8d1b054e077c7e7871b01be02dc183806c808b00e41848ccf047638bc3de810c803700e41848ccf003601dc2da805f1c5e5e6411d87b70f7a007cb06810c803729941848ccf0b5616d400d8eab09520d4200dc07714ca00e40288f430036058c1848ccf038e03dcb2093670026098cb3580448037071c1848ccf007201447de8a651e8603dc00482c105ca16ac2da8e310296057405a8f8706a212a42568f8501d20d44032801b266e087c9eb40518612333c01c8e2f0b5616d400587bb0952155a022c07700120c2416082e500a2085c65d80b5051900e618482c1034e00e402e8045073e071c1608a650612333c2d585b500d20c6c3c58eab0fa6129c1a8406980ee0c2416085b501b612a4059404580ba0b0401c830918fa2994667823b00d21f0c3c5810d25e20112034c309058216d4858849880bb0b0401c830918fa2994667806924ce01161608309034e1aac1cf81f706b2159c00c8373008a06dc9b08fe8808b3d540228f4880a73d4c0db90108087162c17280ee807301a401c8263008500e6029806906120b043558c7d095e00e402e97608073014c034830905821aac25781a7073e42c463e8a65199e16ac3e989230d7a162c01c80ab036e3d4c7aa87251ead017603b8309058242c402980690d5612bc22b82270256004c0d3839f065602bc5328ccf00ba1edc0fb8567003101761cf8309058242c402487d10ed20dc43d394390f1e01dca8882c10b7616e41fc8fe11dee296411886bd04961aec4c780bd1c260174794406980ee0c2416080b280a70c2406482c1061216d48589443008701dc18482c10b5631f485882270083004c062403985be338201ac32b00a6010c00592511c821f4a008c07701ea002c195801f0022333c01a805904a6035c24f8040806b038c3df821480230e0c005c0110386004411d807700fe002c00883b5006a333c19c802b00f60124bcd825307021efc035830a806b01dc03f800b00220ed419c802b00f60124206829a802301dc005807f00120ed412983b10756091c1b18351062a333c041801106ee00d403a401180ee0ed41d8836306a2333c041831500d2091c1278009001601fc015890106521364bcd807b08d212ec01c8049081a03bc008403580ee0d446678083062a00241bb809b18de01dc04182db0069026e03b8351199e020c18a8c7f02da026c031819301c901d603a81e913b501d603b8201132e0b444dc406981420322028cab503b62b7201fc03107ed002e1da80c900ee01fc1da800b007e094c459804d00ee570424e823b00ee570416f8069005900fe005819e806b01dc4f1400b80ee0ed4004852500ea1efc07e800b099a0a1c02b807704a607e4496400b80ee01fc05083b500ea1efc3fa803f0756002429287c500a203ec07e811102ce4844184810b023224ec36e84dd046a094c49683c90016034c2b880bf01da06ec6fc8543047a00d44cb411980ee0ed40048525022206445e784ec822301dc45940fd80ee0ed403a83ab001214943df87c50fea00fc02880fb01fa059c12988b3049e))) (q (ReplayFast.packedGroup 6 0x5c004803d000631e4008801707ba065c050933504ca002c0c88ccf01ce2994016858b03d9000e01e800900060014567800b87ba09d412180a108a6123c99a82651d4e064480587d7009601e4a7a40058022017c07382db14ca2b7c0cb80a1004a2b4a001c0110002017c01e8009002e0fa4001846b005606bc00282db054232e4ac28849114a566c0058fa911b600b407080d918ad00b603b8243005a59dc752400b80ee120c0214005800201dc0d7800308d600640058005090600fc6614005800a0042005c0010022000c2358019001500ae004803d000601e4532400ba016090c0058449019610e4661400b80be03cc01f81ad2009001622480cb056610e42438cc280070fa401a800314ca00e401d800503220bbc0258329026d0016000807700be00440028039007601cc1ec8019002e0f74108804b04aa0e841f184d9099602349dd8307177a2c8c21a80cb1051000e01a8019003e06bc005804b032200ac1ee8001002206bc00180451f52112406581f1020e0e1c1c48837109257740238ced1841011e00080770502313a022c00100ee06bc1f48889234607ec1ff841f050210d44528849072d00d6008800100ee017c00c801701ce0b6c532800b009606441ee80e1008603647d48c570502100401a403d80ee017c01e8d170089002e0008077001610fc0318052807b2b340048017007a31da015c001032208bc23587bd005623c4ba5402b80ee00040c8821108d6072c1d084cb0056171cbcd81130ae607ea01ec0110002017c1f495fb114e20e44518927080e56243ef8019197611ac005804714ca041c06591a30892107c5f280f3188e0cdc01e404787b200e47858c46807b0e1c80b401980be01dc00084f1009d0026566803d00322cac0048011002e58a48cc88a3004646dc63b4045802e31da01ec01919b60f7413a8191007900660118a65000201142358019159a2cac00b82ff18ee000400891b707d2228c452937b109214ccaed8cc8808b00645668011002e2cac63b80931976104c16d82068033299466d82430142114c66781a7003100ee000803a80873024008403f97ee0044ac48ae0807b01e4025402f913a00ba01dc74f239a07ea01cc18d00e500de03b8e34806b10ac02340318b7e0592016c2432d9d00a60d18114804f017c0664007873e001a006c40b0019008e02f8cd680431dac186401f8042368a00dc0370075005e1d88016803308e47ca4017800200c41ef80312ca6005c065843100ee047200bc00100ee00a407f8023003e00c43e98019092e0cac081801708e600dc1d180270832054c222954505e6006c048402780ee495497f86c92b4603cc06a8b75013e06b404a8e751cda39e44928e728047008c018838f0031008e03b80010062006424b8473004650240634023800201dc00c8103003e019401480ff240200c4082843d0ed20cac00b847300464f9c72c82f32b2203c41048be3004e037407c89dc8047000400f8103006210f400c84970656008a00fc00100ee00c401480ff0fa6006424b8103002e11cc01b82fd02ce58c4399843d0696414cad5814f05e601c443b974301d6000417e843d0062125c1958473003e333c900802d000201dc21e803108e6277470980d10472016a016c077010a0a3a00fc00100ee125c195801f0f02047400d8e7680531aac00cc019000200c42308034803301dc00c8525086500660008060802f00c400b87a901fe0954124809c802f00040818031002e125c17f40178062006401e80168033000403b803108e65b14063401780625b1400080770032005c0818453006211cc0148133199e1b9400d819913ba04f409181871bd2214c42481d5197500a60008019002e040c018802388e6008a013c0291542064c1c28719004d00a674181b51cf9009e74885691db1008e66786e5003605140c381771cfa06dc745401b80ee021200cc00100ee040c20a803108e600dc218803f0922054c220823307e60ccc0428090802f01dc00080270062008c24b832b006e02bc00c8453095a5b148f2801b2b020dcc00b82c7000201dc0188473006e02bc08180770dca03cc65d811d01aa02ec5ba826f027a35341ca4027800200c40118497092601248f286ab2b024804341402380ee00dc059401b85ce08ac0874019800200dc63e803108e60c6c1269266802f5b1478b965480270f7c000c309199e017c000401180ee2772000c07713ba0004081835100ee00440e380010582098c0098445058e022c65d82f3029e08846a6810080270ec4000401188660002001c05f19b1000600082c11655000603b801900260b9400882690612000400b8055199e0b040018e1329ba4664451801b15964f3c0d486750145006e00080890025000e03b80190026000402a82e5002203cc16080f100361fe422e8002803701dc00c801300220c24000801705821794a808bbf152e0fa408e919c803301dc00982e50022000402a89b713b62dd43fc80092af5004e1728cda80230b9466d80770612000400b8055199e00444db89db0ff256ec00988a305060064545968312b1006603b8011136e000402a89db0ff2104c2f2801920c224c442c801a803301dc00889b7000201544ed87f90026228c0df82c71eb20e041848ccf2b761e4400c8859126251943a089aa8033000420985e50035004e00084130bca) (q (ReplayFast.packedGroup 4 0x1400b800d16262c241c3800e801b000400880030036002453280071e86068c108804b000a00547c384ad09523e2c0068661002201dc00081a3042212b47c584a91f0a18d400d92892c2e467c743831f282a00742a084b70042267c14480a4802b0044005801b0f1900360088ef51f0e3e147c580cf256d002e000805f00ee0044003801b001229940d182110096001411783dd0032007c006800b01e203cc00a9363199e38bc3df81df05f6047477a40158002068c10880090946012a006c4a300be1b949b18ccf1c5e1e44006806f02ee061a006d0310ad23e32003c00100ee004402f81a30422002402580050036005c2518049001a001c09290b1010e005413f80270dca00c4012400780ee004402f80050012003400d801708360fac1ae8029078a00dc0038027004b0c1c32a9002801b004403b8049003600340d195c3241e0102005c1c9005d002600880010346084400d8019003e11ac04c8009002201dc00d800d24fd0026000801100ee068c108822f0036003449680b101910016008801b14ca005c63b80050066005c00c8cbb00ee017c0088009004e1b9401182db20062e4c1838283012e470c2244009882202e4258808f014e008c00882db188e45dc1c388a31076249c0658f1b11aa333a002c01100ee006c223807c8007) (ReplayFast.packedGroup 2 0x201e400187f5000a29942c5801319910006000804b01ea000a000c0030fea064400040058046005c0018ccf0142103a000c001045d000e000800303460844004804b094600040018007034608bc00287bf09c208b2002c0110006002c003801b14ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36299 : (runProg 6 (evenMask 217) (s36299,get4 s36299 0) p36299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h62 h68 h80 h84 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have good : Claims4 f s36299 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3296 124),(R (R Z7428 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z776,Z4926,Z776,Z776⟩,⟨(R u29 Z1554 29),Z5597,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u44 Z2452 44),Z6456,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R u1 Z213 1),Z3536,Z7510,(R u1 Z213 1)⟩,⟨Z1117,Z5088,Z1117,Z1117⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5736 u62 62) u126 126),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2617 113),Z6903,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z3811,Z7665,(R (R Z374 u4 4) u16 16)⟩,⟨(R u84 Z1245 84),Z5238,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2048,Z6052,Z2048,Z2048⟩,⟨Z2831,(R (R Z7069 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z536,Z4804,Z536,Z536⟩,⟨Z1413,(R (R Z5471 u62 62) u126 126),Z1413,Z1413⟩,⟨(R Z2239 u108 108),Z6280,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7295 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R (R Z7447 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z936,(R (R Z4977 u62 62) u126 126),Z936,Z936⟩,⟨(R u93 Z1592 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),Z6504,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z275,Z3613,Z7536,Z275⟩,⟨Z1154,Z5121,Z1154,Z1154⟩,⟨Z1850,(R (R Z5763 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u84 Z2667 84),(R (R Z6942 u16 16) u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,Z7703,(R u1 Z408 1)⟩,⟨Z1310,(R (R Z5283 u62 62) u126 126),Z1310,Z1310⟩,⟨(R Z2077 u103 103),Z6098,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2850,Z7092,Z2850,Z2850⟩⟩,⟨⟨Z558,Z4827,Z558,Z558⟩,⟨(R u124 Z1449 124),(R (R Z5501 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z6318 u16 16) u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u124 Z3031 124),Z7314,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3417,(R (R Z7465 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u84 Z1019 84),Z5006,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1655 u80 80),(R (R Z5680 u39 39) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2531 49),Z6564,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z294,Z3649,Z7578,Z294⟩,⟨Z1198,(R (R Z5157 u39 39) u103 103),Z1198,Z1198⟩,⟨Z1940,(R (R Z5812 u62 62) u126 126),Z1940,Z1940⟩,⟨Z2744,Z6974,Z2744,Z2744⟩⟩,⟨⟨Z483,Z4740,Z7747,Z483⟩,⟨Z1344,Z5421,Z1344,Z1344⟩,⟨Z2136,Z6146,Z2136,Z2136⟩,⟨Z2870,Z7162,Z2870,Z2870⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4859,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1483 29),Z5535,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),Z6352,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3087 124),Z7364,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3491,Z7489,(R u84 (R u68 Z175 68) 84)⟩,⟨(R Z1065 u17 17),(R (R Z5030 u39 39) u103 103),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1756,(R (R Z5715 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u49 Z2578 49),Z6664,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z331,Z3758,Z7643,Z331⟩,⟨Z1229,(R (R Z5192 u62 62) u126 126),Z1229,Z1229⟩,⟨Z1969,(R (R Z5848 u62 62) u126 126),Z1969,Z1969⟩,⟨(R Z2782 u126 126),Z7023,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z505,Z4761,Z7790,Z505⟩,⟨Z1370,Z5447,Z1370,Z1370⟩,⟨(R Z2188 u108 108),Z6216,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2892,Z7203,Z2892,Z2892⟩⟩,⟨⟨(R Z719 u80 80),Z4885,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5561 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),Z6408,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3234,(R (R Z7408 u16 16) u80 80),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3307 124),(R (R Z7432 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R (R Z905 u17 17) u20 20),Z4933,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u29 Z1564 29),Z5608,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2482 u108 108),Z6464,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3547,Z7516,(R u65 Z232 65)⟩,⟨Z1128,Z5093,Z1128,Z1128⟩,⟨Z1819,(R (R Z5741 u62 62) u126 126),Z1819,Z1819⟩,⟨(R Z2649 u60 60),Z6918,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z3823,Z7677,(R (R Z379 u4 4) u16 16)⟩,⟨Z1254,(R (R Z5250 u39 39) u103 103),Z1254,Z1254⟩,⟨(R Z2055 u39 39),Z6068,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2837 u103 103),(R (R Z7073 u16 16) u80 80),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z543,(R (R Z4811 u62 62) u126 126),Z543,Z543⟩,⟨Z1425,Z5477,Z1425,Z1425⟩,⟨(R u44 Z2244 44),(R (R Z6294 u16 16) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z2987 124),(R (R Z7299 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3337,(R (R Z7451 u16 16) u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z4989 u62 62) u126 126),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1604,Z5642,Z1604,Z1604⟩,⟨(R u113 Z2512 113),Z6524,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z282,Z3618,Z7554,Z282⟩,⟨Z1167,Z5131,Z1167,Z1167⟩,⟨(R u68 Z1857 68),Z5768,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6947,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,Z7711,(R u65 Z441 65)⟩,⟨Z1323,(R (R Z5288 u39 39) u103 103),Z1323,Z1323⟩,⟨(R Z2081 u103 103),(R (R Z6110 u16 16) u80 80),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2855,Z7107,Z2855,Z2855⟩⟩,⟨⟨Z562,Z4837,Z562,Z562⟩,⟨(R u84 Z1453 84),Z5511,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2312 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3035 124),Z7319,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3452,(R (R Z7475 u16 16) u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u84 (R u68 Z1025 68) 84),Z5011,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z1712,(R (R Z5686 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z6586,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z299,Z3677,Z7596,Z299⟩,⟨Z1203,(R (R Z5166 u39 39) u103 103),Z1203,Z1203⟩,⟨Z1950,(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),Z1950,Z1950⟩,⟨Z2757,Z6984,Z2757,Z2757⟩⟩,⟨⟨Z491,Z4744,Z7759,Z491⟩,⟨Z1352,(R (R Z5429 u62 62) u126 126),Z1352,Z1352⟩,⟨Z2156,Z6154,Z2156,Z2156⟩,⟨Z2875,(R (R Z7189 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4866 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),Z5541,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z6364,Z2329,Z2329⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7375,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z3498,Z7495,(R u84 (R u68 Z179 68) 84)⟩,⟨(R u93 Z1082 93),(R (R Z5040 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1762 u97 97),Z5721,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2588 49),Z6692,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,Z3763,Z7648,Z343⟩,⟨(R u84 Z1233 84),Z5212,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1973,Z5859,Z1973,Z1973⟩,⟨(R Z2786 u126 126),Z7037,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z509,Z4770,Z7804,Z509⟩,⟨Z1386,Z5455,Z1386,Z1386⟩,⟨(R u44 Z2198 44),Z6240,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u113 Z2921 113),Z7213,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z724,(R (R Z4899 u62 62) u126 126),Z724,Z724⟩,⟨(R u29 Z1503 29),Z5568,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z6418,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3245,(R (R Z7412 u16 16) u80 80),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3314 u126 126),(R (R Z7436 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u84 Z921 84),Z4957,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1568 29),(R (R Z5615 u62 62) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6478,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z255,Z3581,Z7521,Z255⟩,⟨Z1142,Z5101,Z1142,Z1142⟩,⟨Z1824,Z5749,Z1824,Z1824⟩,⟨(R (R Z2653 u20 20) u60 60),Z6928,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u68 Z386 68),Z3843,Z7691,(R u68 Z386 68)⟩,⟨(R u93 Z1286 93),Z5259,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2069,Z6080,Z2069,Z2069⟩,⟨Z2841,(R (R Z7080 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z547,Z4816,Z547,Z547⟩,⟨(R u84 Z1441 84),(R (R Z5484 u39 39) u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 Z2251 44),(R (R Z6302 u16 16) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z2999,(R (R Z7304 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3382,(R (R Z7456 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u84 Z970 84),Z4996,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1628,Z5656,Z1628,Z1628⟩,⟨(R u49 Z2523 49),Z6538,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z286,Z3633,Z7559,Z286⟩,⟨Z1181,Z5141,Z1181,Z1181⟩,⟨Z1871,(R (R Z5781 u62 62) u126 126),Z1871,Z1871⟩,⟨(R u49 Z2693 49),Z6953,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z455,Z3885,Z7738,Z455⟩,⟨Z1330,Z5299,Z1330,Z1330⟩,⟨(R u45 Z2096 45),Z6118,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2859,Z7123,Z2859,Z2859⟩⟩,⟨⟨Z568,(R (R Z4847 u62 62) u126 126),Z568,Z568⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5522,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2316 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,Z7334,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R (R Z7480 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u84 (R u68 Z1031 68) 84),Z5015,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R Z1736 u33 33),Z5694,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2555 113),Z6608,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z308,Z3694,Z7604,Z308⟩,⟨Z1210,Z5172,Z1210,Z1210⟩,⟨Z1956,(R (R Z5827 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2763,Z6993,Z2763,Z2763⟩⟩,⟨⟨Z497,Z4750,Z7770,Z497⟩,⟨Z1356,(R (R Z5435 u39 39) u103 103),Z1356,Z1356⟩,⟨Z2179,Z6180,Z2179,Z2179⟩,⟨Z2882,(R (R Z7193 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z671,(R (R Z4874 u62 62) u126 126),Z671,Z671⟩,⟨(R u93 Z1491 93),(R (R Z5549 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z6380,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7399 u16 16) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3505,Z7500,(R u84 (R u68 Z183 68) 84)⟩,⟨Z1095,(R (R Z5052 u62 62) u126 126),Z1095,Z1095⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z5726 u39 39) u103 103),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2602 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3773,Z7654,(R Z350 u103 103)⟩,⟨Z1237,Z5218,Z1237,Z1237⟩,⟨Z2030,(R (R Z5871 u62 62) u126 126),Z2030,Z2030⟩,⟨Z2805,Z7048,Z2805,Z2805⟩⟩,⟨⟨Z513,(R (R Z4776 u39 39) u103 103),Z7816,Z513⟩,⟨Z1405,Z5459,Z1405,Z1405⟩,⟨Z2230,Z6252,Z2230,Z2230⟩,⟨(R u113 Z2934 113),Z7230,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4909,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),Z5576,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),Z6432,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3261,(R (R Z7418 u16 16) u80 80),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3320,(R (R Z7442 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z926,Z4967,Z926,Z926⟩,⟨(R u93 Z1582 93),(R (R Z5625 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),Z6488,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z264,Z3591,Z7529,Z264⟩,⟨Z1146,(R (R Z5113 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u44 Z1832 44),(R (R Z5759 u62 62) u126 126),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u124 Z2662 124),(R (R Z6936 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z395,Z3854,Z7697,Z395⟩,⟨(R u93 Z1299 93),Z5268,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2073,Z6088,Z2073,Z2073⟩,⟨Z2845,Z7084,Z2845,Z2845⟩⟩,⟨⟨Z554,Z4820,Z554,Z554⟩,⟨Z1445,(R (R Z5492 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u44 Z2260 44),(R (R Z6310 u16 16) u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z3026 124),Z7308,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨Z88,Z3395,(R (R Z7460 u16 16) u80 80),Z88⟩,⟨Z980,Z5002,Z980,Z980⟩,⟨(R Z1632 u16 16),(R (R Z5670 u62 62) u126 126),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2527 49),Z6552,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z290,Z3642,Z7569,Z290⟩,⟨Z1193,(R (R Z5149 u39 39) u103 103),Z1193,Z1193⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5792 u39 39) u103 103),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2719 113),Z6957,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z472,Z4736,Z7743,Z472⟩,⟨Z1336,(R (R Z5308 u62 62) u126 126),Z1336,Z1336⟩,⟨(R u109 Z2121 109),Z6132,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2866,Z7144,Z2866,Z2866⟩⟩,⟨⟨(R u68 Z593 68),Z4852,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u29 Z1470 29),Z5528,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),(R (R Z6346 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3080 124),Z7344,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,(R (R Z7485 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u84 Z1037 84),Z5025,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1751,(R (R Z5707 u62 62) u126 126),Z1751,Z1751⟩,⟨Z2574,Z6620,Z2574,Z2574⟩⟩,⟨⟨(R Z323 u39 39),Z3730,Z7633,(R Z323 u39 39)⟩,⟨Z1217,Z5179,Z1217,Z1217⟩,⟨Z1963,(R (R Z5834 u39 39) u103 103),Z1963,Z1963⟩,⟨Z2773,Z7005,Z2773,Z2773⟩⟩,⟨⟨Z501,Z4756,Z7783,Z501⟩,⟨Z1360,Z5442,Z1360,Z1360⟩,⟨(R Z2184 u108 108),Z6194,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2888,(R (R Z7199 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4878 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),Z5555,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z6392,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7403 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3528,Z7506,(R u84 (R u68 Z187 68) 84)⟩,⟨Z1108,Z5064,Z1108,Z1108⟩,⟨Z1800,(R (R Z5731 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2613 113),Z6895,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z356,Z3797,Z7659,Z356⟩,⟨Z1241,(R (R Z5227 u39 39) u103 103),Z1241,Z1241⟩,⟨Z2044,(R (R Z6044 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2818,Z7057,Z2818,Z2818⟩⟩,⟨⟨Z522,Z4799,Z522,Z522⟩,⟨Z1409,Z5464,Z1409,Z1409⟩,⟨Z2235,Z6264,Z2235,Z2235⟩,⟨Z2956,Z7259,Z2956,Z2956⟩⟩,⟨⟨(R Z771 u80 80),Z4915,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5586 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),Z6444,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3273,(R (R Z7423 u16 16) u80 80),Z3273,Z3273⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3297 124),(R (R Z7429 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z883,Z4928,Z883,Z883⟩,⟨(R u29 Z1555 29),(R (R Z5600 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2459 u16 16),Z6458,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3538,Z7511,(R u65 Z221 65)⟩,⟨Z1118,Z5089,Z1118,Z1118⟩,⟨(R Z1815 u97 97),Z5737,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2626,Z6906,Z2626,Z2626⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),Z3813,Z7666,(R (R Z375 u4 4) u16 16)⟩,⟨(R u84 Z1246 84),(R (R Z5239 u39 39) u103 103),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2049,Z6062,Z2049,Z2049⟩,⟨(R Z2834 u103 103),(R (R Z7070 u16 16) u80 80),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z539,(R (R Z4805 u39 39) u103 103),Z539,Z539⟩,⟨Z1414,Z5472,Z1414,Z1414⟩,⟨(R Z2240 u108 108),Z6284,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z2975 124),(R (R Z7296 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3327,(R (R Z7448 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z4980,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u93 Z1593 93),Z5632,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z6512,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,Z3614,Z7537,Z276⟩,⟨Z1155,(R (R Z5125 u62 62) u126 126),Z1155,Z1155⟩,⟨(R u68 Z1851 68),(R (R Z5764 u39 39) u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2668 124),(R (R Z6944 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z429,Z3868,Z7706,Z429⟩,⟨Z1316,Z5284,Z1316,Z1316⟩,⟨(R Z2078 u103 103),Z6102,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2851,Z7093,Z2851,Z2851⟩⟩,⟨⟨Z559,Z4829,Z559,Z559⟩,⟨(R u84 Z1450 84),(R (R Z5504 u62 62) u126 126),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2299 45),(R (R Z6320 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3032 124),Z7315,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3422,(R (R Z7466 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u84 Z1020 84),Z5007,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1656 u80 80),(R (R Z5681 u39 39) u103 103),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2532 49),Z6572,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z295,Z3651,Z7588,Z295⟩,⟨Z1199,Z5161,Z1199,Z1199⟩,⟨Z1943,(R (R Z5816 u62 62) u126 126),Z1943,Z1943⟩,⟨Z2750,Z6976,Z2750,Z2750⟩⟩,⟨⟨Z486,Z4741,Z7754,Z486⟩,⟨Z1345,Z5422,Z1345,Z1345⟩,⟨(R u44 Z2150 44),Z6148,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2871,(R (R Z7173 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4860 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),Z5536,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z6354,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3089 124),Z7365,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3493,Z7490,(R u68 Z176 68)⟩,⟨(R u93 Z1070 93),(R (R Z5032 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1759 u97 97),Z5716,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2579 49),Z6668,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z332,Z3759,Z7644,Z332⟩,⟨Z1230,Z5208,Z1230,Z1230⟩,⟨Z1970,Z5849,Z1970,Z1970⟩,⟨Z2783,Z7026,Z2783,Z2783⟩⟩,⟨⟨Z506,(R (R Z4766 u62 62) u126 126),Z7793,Z506⟩,⟨Z1376,(R (R Z5452 u62 62) u126 126),Z1376,Z1376⟩,⟨Z2189,Z6224,Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z7204,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4887 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1500,(R (R Z5562 u39 39) u103 103),Z1500,Z1500⟩,⟨(R Z2381 u126 126),Z6410,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3235,(R (R Z7409 u16 16) u80 80),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3308 124),(R (R Z7433 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z4935 u62 62) u126 126),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u29 Z1565 29),(R (R Z5609 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6470,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3564,Z7517,(R u65 Z233 65)⟩,⟨Z1137,(R (R Z5094 u39 39) u103 103),Z1137,Z1137⟩,⟨(R u44 Z1820 44),Z5742,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6921,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u68 Z380 68),Z3829,Z7678,(R u68 Z380 68)⟩,⟨(R u29 Z1255 29),Z5254,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2056,Z6070,Z2056,Z2056⟩,⟨(R Z2838 u103 103),(R (R Z7074 u16 16) u80 80),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z544,Z4812,Z544,Z544⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5479 u62 62) u126 126),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2246 44),(R (R Z6296 u16 16) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z2988 124),(R (R Z7301 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3339,(R (R Z7452 u16 16) u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u84 Z967 84),Z4990,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1606,(R (R Z5648 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z6528,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z283,Z3619,Z7555,Z283⟩,⟨Z1170,(R (R Z5136 u62 62) u126 126),Z1170,Z1170⟩,⟨(R u68 Z1860 68),Z5770,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6948,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,Z7719,(R u65 Z446 65)⟩,⟨Z1327,(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126),Z1327,Z1327⟩,⟨Z2082,(R (R Z6112 u16 16) u80 80),Z2082,Z2082⟩,⟨Z2856,Z7108,Z2856,Z2856⟩⟩,⟨⟨Z563,(R (R Z4841 u39 39) u103 103),Z563,Z563⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5515,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2313 109),(R (R Z6331 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3037,Z7320,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3454,(R (R Z7477 u16 16) u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u84 (R u68 Z1027 68) 84),Z5012,(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨Z1723,Z5689,Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z6588,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3679,Z7599,Z300⟩,⟨Z1204,(R (R Z5168 u39 39) u103 103),Z1204,Z1204⟩,⟨Z1951,(R (R Z5822 u39 39) u103 103),Z1951,Z1951⟩,⟨(R Z2758 u62 62),Z6987,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z492,Z4745,Z7762,Z492⟩,⟨Z1353,Z5431,Z1353,Z1353⟩,⟨Z2170,Z6156,Z2170,Z2170⟩,⟨Z2876,(R (R Z7190 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4867,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),Z5542,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z6366,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3100 124),Z7376,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3500,Z7496,(R u68 Z180 68)⟩,⟨(R u93 Z1083 93),Z5043,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1763 u97 97),(R (R Z5723 u62 62) u126 126),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2589 49),Z6696,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z347,Z3764,Z7650,Z347⟩,⟨(R u84 Z1234 84),Z5213,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1974,(R (R Z5862 u62 62) u126 126),Z1974,Z1974⟩,⟨Z2787,Z7039,Z2787,Z2787⟩⟩,⟨⟨Z510,Z4773,Z7808,Z510⟩,⟨Z1400,(R (R Z5456 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u44 Z2199 44),Z6242,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u113 Z2927 113),Z7227,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4903 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5570 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z6420,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3258,(R (R Z7414 u16 16) u80 80),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3317,(R (R Z7438 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u84 Z922 84),(R (R Z4958 u39 39) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1569 29),Z5616,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6480,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z261,Z3582,Z7522,Z261⟩,⟨Z1143,Z5104,Z1143,Z1143⟩,⟨(R u44 Z1826 44),(R (R Z5752 u62 62) u126 126),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z6932 u16 16) u80 80),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z389,Z3847,Z7692,Z389⟩,⟨(R u93 Z1287 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2070,Z6082,Z2070,Z2070⟩,⟨Z2842,(R (R Z7081 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z548,Z4817,Z548,Z548⟩,⟨Z1442,(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),Z1442,Z1442⟩,⟨(R u44 Z2253 44),(R (R Z6303 u16 16) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3012,(R (R Z7305 u16 16) u80 80),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3384,(R (R Z7457 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u84 Z971 84),Z4998,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1629 u16 16),(R (R Z5661 u62 62) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2524 49),Z6540,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z287,Z3635,Z7560,Z287⟩,⟨Z1184,Z5144,Z1184,Z1184⟩,⟨(R u109 Z1905 109),(R (R Z5784 u62 62) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6954,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z459,Z3886,Z7739,Z459⟩,⟨Z1332,(R (R Z5301 u62 62) u126 126),Z1332,Z1332⟩,⟨(R u109 Z2110 109),Z6120,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2860,Z7124,Z2860,Z2860⟩⟩,⟨⟨(R u44 Z569 44),Z4849,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u124 Z1458 124),(R (R Z5524 u39 39) u103 103),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2317 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3044,Z7335,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,(R (R Z7481 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u84 (R u68 Z1032 68) 84),(R (R Z5019 u62 62) u126 126),(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨(R Z1737 u33 33),(R (R Z5700 u62 62) u126 126),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2556 113),Z6612,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z314,Z3725,Z7606,Z314⟩,⟨Z1211,Z5174,Z1211,Z1211⟩,⟨Z1960,(R (R Z5828 u39 39) u103 103),Z1960,Z1960⟩,⟨Z2764,Z6995,Z2764,Z2764⟩⟩,⟨⟨Z498,Z4751,Z7774,Z498⟩,⟨Z1357,Z5436,Z1357,Z1357⟩,⟨Z2180,Z6184,Z2180,Z2180⟩,⟨Z2883,(R (R Z7194 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R Z692 u16 16),Z4875,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1492 93),Z5550,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),Z6382,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7400 u16 16) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z3506,Z7501,(R u84 (R u68 Z184 68) 84)⟩,⟨Z1096,Z5053,Z1096,Z1096⟩,⟨(R Z1789 u33 33),(R (R Z5727 u39 39) u103 103),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2603 113),Z6891,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3774,Z7655,(R Z351 u103 103)⟩,⟨(R u84 Z1238 84),(R (R Z5220 u62 62) u126 126),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2041,Z6030,Z2041,Z2041⟩,⟨(R Z2810 u39 39),Z7049,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z517,Z4780,Z7833,Z517⟩,⟨Z1406,Z5460,Z1406,Z1406⟩,⟨Z2231,Z6256,Z2231,Z2231⟩,⟨(R u113 Z2939 113),Z7240,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z750,Z4911,Z750,Z750⟩,⟨(R u93 Z1528 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z6434,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3263,(R (R Z7419 u16 16) u80 80),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3321,(R (R Z7443 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z927,Z4969,Z927,Z927⟩,⟨(R u93 Z1583 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2496 49),Z6496,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z265,Z3594,Z7530,Z265⟩,⟨Z1147,Z5117,Z1147,Z1147⟩,⟨(R u44 Z1835 44),Z5760,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6938 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u68 Z398 68),Z3855,Z7699,(R u68 Z398 68)⟩,⟨(R Z1304 u81 81),(R (R Z5275 u62 62) u126 126),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2074,Z6090,Z2074,Z2074⟩,⟨Z2846,Z7085,Z2846,Z2846⟩⟩,⟨⟨Z555,Z4822,Z555,Z555⟩,⟨(R u124 Z1446 124),Z5493,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R u44 Z2263 44) u60 60),(R (R Z6312 u16 16) u80 80),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3028 124),Z7309,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3397,(R (R Z7462 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z988 u81 81),Z5003,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1647,(R (R Z5672 u39 39) u103 103),Z1647,Z1647⟩,⟨(R u49 Z2528 49),Z6554,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z291,Z3644,Z7570,Z291⟩,⟨Z1195,Z5150,Z1195,Z1195⟩,⟨Z1924,(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z6958,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z475,Z4737,Z7744,Z475⟩,⟨Z1341,Z5309,Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z6136,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,Z7146,Z2867,Z2867⟩⟩,⟨⟨Z594,Z4855,Z594,Z594⟩,⟨(R u29 Z1473 29),(R (R Z5530 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R (R Z6347 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3082 124),Z7351,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3467,(R (R Z7486 u16 16) u80 80),(R u68 Z172 68)⟩,⟨(R u29 Z1044 29),(R (R Z5027 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1752,(R (R Z5709 u39 39) u103 103),Z1752,Z1752⟩,⟨Z2575,Z6624,Z2575,Z2575⟩⟩,⟨⟨(R Z325 u39 39),Z3733,Z7634,(R Z325 u39 39)⟩,⟨Z1221,(R (R Z5181 u62 62) u126 126),Z1221,Z1221⟩,⟨Z1965,(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126),Z1965,Z1965⟩,⟨Z2776,Z7008,Z2776,Z2776⟩⟩,⟨⟨Z502,Z4757,Z7785,Z502⟩,⟨Z1362,Z5443,Z1362,Z1362⟩,⟨(R Z2185 u108 108),Z6198,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2889,(R (R Z7200 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z696,(R (R Z4879 u39 39) u103 103),Z696,Z696⟩,⟨(R u93 Z1496 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z6396,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7405 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u68 Z189 68),Z3531,Z7507,(R u68 Z189 68)⟩,⟨Z1111,(R (R Z5065 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1811,Z5732,Z1811,Z1811⟩,⟨(R u113 Z2614 113),Z6900,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z357,Z3799,Z7661,Z357⟩,⟨Z1242,Z5231,Z1242,Z1242⟩,⟨Z2045,Z6046,Z2045,Z2045⟩,⟨Z2820,Z7059,Z2820,Z2820⟩⟩,⟨⟨Z524,Z4800,Z524,Z524⟩,⟨Z1410,(R (R Z5465 u39 39) u103 103),Z1410,Z1410⟩,⟨(R Z2236 u108 108),Z6272,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2966,Z7267,Z2966,Z2966⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4919 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1534 93),Z5588,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z6450,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3274,(R (R Z7424 u16 16) u80 80),Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3298,(R (R Z7430 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z900,(R (R Z4929 u39 39) u103 103),Z900,Z900⟩,⟨(R u29 Z1556 29),Z5604,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2469,Z6460,Z2469,Z2469⟩⟩,⟨⟨(R u65 Z226 65),Z3540,Z7512,(R u65 Z226 65)⟩,⟨Z1119,Z5090,Z1119,Z1119⟩,⟨(R (R Z1817 u97 97) u103 103),Z5738,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2628,Z6912,Z2628,Z2628⟩⟩,⟨⟨(R Z377 u16 16),Z3820,Z7673,(R Z377 u16 16)⟩,⟨Z1247,Z5241,Z1247,Z1247⟩,⟨Z2050,Z6064,Z2050,Z2050⟩,⟨Z2835,(R (R Z7071 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z541,Z4806,Z541,Z541⟩,⟨Z1416,(R (R Z5473 u39 39) u103 103),Z1416,Z1416⟩,⟨Z2241,Z6286,Z2241,Z2241⟩,⟨(R u124 Z2976 124),(R (R Z7297 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3328,(R (R Z7449 u16 16) u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z958 u17 17) u20 20),Z4981,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u93 Z1594 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),Z6516,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z277,Z3615,Z7538,Z277⟩,⟨Z1158,Z5127,Z1158,Z1158⟩,⟨(R u68 Z1854 68),(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z6945 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,Z7707,(R u65 Z434 65)⟩,⟨Z1321,(R (R Z5285 u39 39) u103 103),Z1321,Z1321⟩,⟨(R Z2079 u103 103),Z6106,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2852,Z7094,Z2852,Z2852⟩⟩,⟨⟨Z560,(R (R Z4830 u39 39) u103 103),Z560,Z560⟩,⟨Z1451,Z5505,Z1451,Z1451⟩,⟨(R u45 Z2303 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3033 124),Z7317,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3427,(R (R Z7467 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u84 (R u68 Z1021 68) 84),Z5008,(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R Z1657 u80 80),(R (R Z5683 u39 39) u103 103),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2549 113),Z6580,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z296,Z3672,Z7589,Z296⟩,⟨Z1200,(R (R Z5163 u62 62) u126 126),Z1200,Z1200⟩,⟨Z1947,(R (R Z5817 u39 39) u103 103),Z1947,Z1947⟩,⟨Z2753,Z6981,Z2753,Z2753⟩⟩,⟨⟨Z488,Z4742,Z7755,Z488⟩,⟨Z1349,(R (R Z5423 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u44 Z2151 44),Z6152,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2872,Z7176,Z2872,Z2872⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4862,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),Z5538,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z6360,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3091 124),Z7366,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3495,Z7491,(R u84 (R u68 Z177 68) 84)⟩,⟨(R u93 Z1076 93),(R (R (R (R Z5034 u39 39) u62 62) u103 103) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1760 u97 97),(R (R Z5717 u39 39) u103 103),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2586 49),Z6676,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z334,Z3761,Z7646,Z334⟩,⟨Z1231,Z5209,Z1231,Z1231⟩,⟨Z1971,(R (R Z5852 u62 62) u126 126),Z1971,Z1971⟩,⟨(R Z2784 u126 126),Z7030,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z507,Z4767,Z7795,Z507⟩,⟨Z1380,Z5453,Z1380,Z1380⟩,⟨(R u44 Z2192 44),Z6228,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u49 Z2908 49),Z7206,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z721 u80 80),Z4888,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1501 29),(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z6412,Z2382,Z2382⟩,⟨Z3237,(R (R Z7410 u16 16) u80 80),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3309 124),(R (R Z7434 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R (R Z907 u17 17) u20 20),Z4936,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u29 Z1566 29),Z5610,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6472,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z244,Z3566,Z7519,Z244⟩,⟨Z1139,Z5098,Z1139,Z1139⟩,⟨Z1821,(R (R Z5745 u62 62) u126 126),Z1821,Z1821⟩,⟨(R Z2651 u20 20),Z6926,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z382,Z3830,Z7688,Z382⟩,⟨(R u29 Z1261 29),(R (R Z5256 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2067,Z6072,Z2067,Z2067⟩,⟨(R Z2839 u103 103),(R (R Z7076 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z545,Z4814,Z545,Z545⟩,⟨(R (R Z1439 u20 20) u60 60),Z5480,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u44 Z2247 44),(R (R Z6300 u16 16) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2992,(R (R Z7302 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3373,(R (R Z7453 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u84 Z968 84),Z4991,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1624,(R (R Z5652 u62 62) u126 126),Z1624,Z1624⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6534,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z284,Z3620,Z7556,Z284⟩,⟨Z1172,Z5139,Z1172,Z1172⟩,⟨(R u68 Z1863 68),(R (R Z5772 u62 62) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2681,Z6949,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z447 65),Z3883,Z7733,(R u65 Z447 65)⟩,⟨Z1328,(R (R Z5291 u39 39) u103 103),Z1328,Z1328⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨Z2857,Z7110,Z2857,Z2857⟩⟩,⟨⟨Z564,Z4842,Z564,Z564⟩,⟨(R u124 Z1455 124),(R (R Z5519 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3038,Z7322,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3455,(R (R Z7478 u16 16) u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u84 Z1028 84),(R (R Z5013 u39 39) u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1733 u33 33),(R (R Z5691 u62 62) u126 126),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2553 113),Z6592,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z302,Z3689,Z7600,Z302⟩,⟨Z1205,(R (R (R (R Z5170 u39 39) u62 62) u103 103) u126 126),Z1205,Z1205⟩,⟨Z1953,(R (R Z5824 u39 39) u103 103),Z1953,Z1953⟩,⟨(R Z2759 u62 62),Z6991,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z495,Z4747,Z7765,Z495⟩,⟨Z1354,Z5432,Z1354,Z1354⟩,⟨Z2171,Z6164,Z2171,Z2171⟩,⟨Z2880,(R (R Z7191 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4868 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z6368,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7386,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3501,Z7498,(R u84 (R u68 Z181 68) 84)⟩,⟨(R u93 Z1088 93),(R (R Z5045 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1765,Z5724,Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6884,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3765,Z7651,(R Z348 u103 103)⟩,⟨Z1235,(R (R Z5214 u39 39) u103 103),Z1235,Z1235⟩,⟨Z1975,(R (R Z5864 u62 62) u126 126),Z1975,Z1975⟩,⟨Z2796,Z7041,Z2796,Z2796⟩⟩,⟨⟨Z511,Z4774,Z7811,Z511⟩,⟨Z1402,Z5457,Z1402,Z1402⟩,⟨Z2209,Z6246,Z2209,Z2209⟩,⟨(R u113 Z2928 113),Z7228,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4904,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1506 29),Z5573,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2394 45),Z6426,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3259,(R (R Z7415 u16 16) u80 80),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3318,(R (R Z7439 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z923 84),Z4960,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1580 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z6484,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z262,Z3585,Z7525,Z262⟩,⟨Z1144,Z5105,Z1144,Z1144⟩,⟨(R u44 Z1829 44),(R (R Z5753 u39 39) u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u124 Z2659 124),(R (R Z6934 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u68 Z391 68),Z3850,Z7695,(R u68 Z391 68)⟩,⟨(R u93 Z1292 93),Z5264,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2071,Z6084,Z2071,Z2071⟩,⟨Z2843,Z7082,Z2843,Z2843⟩⟩,⟨⟨Z550,(R (R Z4818 u39 39) u103 103),Z550,Z550⟩,⟨(R u124 Z1443 124),(R (R Z5487 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2255 44),(R (R Z6304 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3018,(R (R Z7306 u16 16) u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3385,(R (R Z7458 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u84 Z972 84),(R (R Z5000 u62 62) u126 126),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1630 u16 16),Z5662,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2525 49),Z6546,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z288,Z3639,Z7567,Z288⟩,⟨Z1186,(R (R Z5146 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u109 Z1906 109),(R (R Z5788 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),Z6955,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z466,Z4733,Z7740,Z466⟩,⟨Z1333,Z5302,Z1333,Z1333⟩,⟨(R u109 Z2115 109),Z6122,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2864,Z7129,Z2864,Z2864⟩⟩,⟨⟨(R u44 Z575 44),Z4850,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5526,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2318 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3051,Z7341,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,(R (R Z7482 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u84 (R u68 Z1034 68) 84),(R (R Z5021 u39 39) u103 103),(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨Z1749,(R (R Z5703 u62 62) u126 126),Z1749,Z1749⟩,⟨(R u113 Z2557 113),Z6614,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z321,Z3726,Z7608,Z321⟩,⟨Z1215,(R (R Z5176 u62 62) u126 126),Z1215,Z1215⟩,⟨Z1961,(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126),Z1961,Z1961⟩,⟨Z2770,Z7003,Z2770,Z2770⟩⟩,⟨⟨Z499,Z4753,Z7775,Z499⟩,⟨Z1358,Z5439,Z1358,Z1358⟩,⟨Z2182,Z6188,Z2182,Z2182⟩,⟨Z2885,(R (R Z7196 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4876 u39 39) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6384,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7401 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3519,Z7502,(R u68 Z185 68)⟩,⟨Z1098,(R (R Z5056 u62 62) u126 126),Z1098,Z1098⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z5728 u39 39) u103 103),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2604 113),Z6892,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3793,Z7656,(R Z352 u103 103)⟩,⟨(R u84 Z1239 84),Z5221,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2042,Z6034,Z2042,Z2042⟩,⟨Z2815,(R (R Z7053 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z518,(R (R Z4782 u62 62) u126 126),Z7836,Z518⟩,⟨Z1407,(R (R Z5462 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2232,Z6258,Z2232,Z2232⟩,⟨Z2942,Z7248,Z2942,Z2942⟩⟩,⟨⟨Z767,Z4912,Z767,Z767⟩,⟨(R u93 Z1529 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2411 109),Z6436,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3264,(R (R Z7421 u16 16) u80 80),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3323,(R (R Z7444 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z929,(R (R Z4971 u39 39) u103 103),Z929,Z929⟩,⟨(R u93 Z1590 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2499 49),Z6500,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z267,Z3595,Z7533,Z267⟩,⟨Z1148,Z5118,Z1148,Z1148⟩,⟨Z1845,(R (R Z5761 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u124 Z2665 124),(R (R Z6940 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z403 u80 80),Z3857,Z7700,(R Z403 u80 80)⟩,⟨Z1307,(R (R Z5277 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2075,Z6092,Z2075,Z2075⟩,⟨Z2847,Z7086,Z2847,Z2847⟩⟩,⟨⟨Z556,(R (R Z4824 u62 62) u126 126),Z556,Z556⟩,⟨(R u84 Z1447 84),(R (R Z5497 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z6314 u16 16) u80 80),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u124 Z3029 124),Z7310,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3399,(R (R Z7463 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u84 Z1017 84),(R (R Z5004 u39 39) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1653 u80 80),Z5673,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2529 49),Z6556,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z292,Z3645,Z7572,Z292⟩,⟨Z1196,(R (R Z5155 u62 62) u126 126),Z1196,Z1196⟩,⟨Z1936,(R (R Z5795 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2731,Z6970,Z2731,Z2731⟩⟩,⟨⟨Z478,Z4738,Z7745,Z478⟩,⟨Z1342,(R (R Z5312 u62 62) u126 126),Z1342,Z1342⟩,⟨(R u109 Z2128 109),Z6138,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2868,Z7148,Z2868,Z2868⟩⟩,⟨⟨(R u68 Z599 68),(R (R Z4857 u62 62) u126 126),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u29 Z1474 29),Z5531,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R (R Z6348 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3083 124),Z7361,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z3488,(R (R Z7487 u16 16) u80 80),(R u84 (R u68 Z173 68) 84)⟩,⟨(R u29 Z1050 29),Z5028,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1753,Z5710,Z1753,Z1753⟩,⟨(R u49 Z2576 49),Z6656,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z328,Z3735,Z7635,Z328⟩,⟨(R Z1224 u20 20),(R (R Z5188 u62 62) u126 126),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1966,Z5839,Z1966,Z1966⟩,⟨Z2779,Z7010,Z2779,Z2779⟩⟩,⟨⟨Z503,Z4758,Z7786,Z503⟩,⟨Z1368,Z5445,Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z6200,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2890,(R (R Z7201 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨Z714,(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126),Z714,Z714⟩,⟨(R u93 Z1497 93),(R (R Z5559 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z6402,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7406 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z194,Z3533,Z7508,Z194⟩,⟨Z1114,(R (R Z5071 u62 62) u126 126),Z1114,Z1114⟩,⟨(R (R Z1812 u97 97) u103 103),Z5733,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2615 113),Z6901,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z363,Z3800,Z7662,Z363⟩,⟨Z1243,(R (R Z5233 u62 62) u126 126),Z1243,Z1243⟩,⟨Z2046,Z6048,Z2046,Z2046⟩,⟨Z2822,Z7066,Z2822,Z2822⟩⟩,⟨⟨Z525,Z4802,Z525,Z525⟩,⟨Z1411,Z5466,Z1411,Z1411⟩,⟨(R Z2237 u108 108),Z6276,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z2969 u60 60) u62 62),Z7271,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z773 u80 80),Z4920,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z5590 u39 39) u103 103),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2424 109),Z6452,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3284,(R (R Z7425 u16 16) u80 80),Z3284,Z3284⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3300,(R (R Z7431 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z901,Z4931,Z901,Z901⟩,⟨(R u29 Z1557 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2475,Z6462,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z227 65),Z3546,Z7513,(R u65 Z227 65)⟩,⟨Z1121,Z5091,Z1121,Z1121⟩,⟨Z1818,Z5739,Z1818,Z1818⟩,⟨Z2634,(R (R Z6917 u16 16) u80 80),Z2634,Z2634⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z3822,Z7674,(R (R Z378 u4 4) u16 16)⟩,⟨Z1251,(R (R Z5245 u62 62) u126 126),Z1251,Z1251⟩,⟨(R Z2053 u39 39),Z6066,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2836 u103 103),(R (R Z7072 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z542,Z4809,Z542,Z542⟩,⟨Z1419,Z5474,Z1419,Z1419⟩,⟨(R u44 Z2243 44),Z6288,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z2986 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3335,(R (R Z7450 u16 16) u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z4983 u39 39) u103 103),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u93 Z1595 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2511 113),Z6520,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z281,Z3617,Z7552,Z281⟩,⟨Z1164,(R (R Z5130 u39 39) u103 103),Z1164,Z1164⟩,⟨Z1856,(R (R Z5767 u39 39) u103 103),Z1856,Z1856⟩,⟨(R u124 Z2671 124),Z6946,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,Z7710,(R u65 Z440 65)⟩,⟨Z1322,(R (R Z5286 u39 39) u103 103),Z1322,Z1322⟩,⟨(R Z2080 u103 103),Z6108,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2853,Z7099,Z2853,Z2853⟩⟩,⟨⟨Z561,(R (R Z4836 u62 62) u126 126),Z561,Z561⟩,⟨(R u124 Z1452 124),(R (R Z5508 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2310 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3034 124),Z7318,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3451,(R (R Z7474 u16 16) u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u84 (R u68 Z1023 68) 84),(R (R Z5010 u62 62) u126 126),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R Z1658 u80 80),(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2550 113),Z6584,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z297,Z3675,Z7595,Z297⟩,⟨Z1201,(R (R Z5165 u39 39) u103 103),Z1201,Z1201⟩,⟨Z1948,(R (R Z5819 u39 39) u103 103),Z1948,Z1948⟩,⟨(R Z2755 u62 62),Z6982,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z489,(R (R Z4743 u39 39) u103 103),Z7758,Z489⟩,⟨Z1350,Z5427,Z1350,Z1350⟩,⟨(R u44 Z2152 44),Z6153,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2874,(R (R Z7188 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4864,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1486 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z6362,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3096 124),Z7369,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3496,Z7492,(R u68 Z178 68)⟩,⟨(R u93 Z1077 93),(R (R Z5035 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1761 u97 97),Z5718,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2587 49),Z6680,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z340,Z3762,Z7647,Z340⟩,⟨(R u84 Z1232 84),Z5211,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1972,(R (R Z5858 u62 62) u126 126),Z1972,Z1972⟩,⟨(R Z2785 u126 126),Z7035,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z508,Z4769,Z7803,Z508⟩,⟨Z1383,Z5454,Z1383,Z1383⟩,⟨(R u44 Z2197 44),(R (R Z6236 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2916,Z7209,Z2916,Z2916⟩⟩,⟨⟨Z722,(R (R Z4896 u62 62) u126 126),Z722,Z722⟩,⟨(R u29 Z1502 29),(R (R Z5565 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z6416,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3242,(R (R Z7411 u16 16) u80 80),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3310,(R (R Z7435 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u84 Z920 84),Z4953,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1567 29),Z5611,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2485 u80 80),Z6476,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z247,Z3575,Z7520,Z247⟩,⟨Z1140,(R (R Z5100 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u44 Z1823 44),(R (R Z5748 u62 62) u126 126),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6927,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u68 Z385 68),Z3841,Z7689,(R u68 Z385 68)⟩,⟨(R u93 Z1281 93),Z5257,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2068,Z6078,Z2068,Z2068⟩,⟨Z2840,(R (R Z7078 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z546,Z4815,Z546,Z546⟩,⟨Z1440,(R (R Z5481 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u44 Z2249 44),(R (R Z6301 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z2997 u126 126),(R (R Z7303 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3375,(R (R Z7455 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u84 Z969 84),Z4993,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1627 u16 16),(R (R Z5655 u39 39) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2522,Z6536,Z2522,Z2522⟩⟩,⟨⟨Z285,Z3632,Z7558,Z285⟩,⟨Z1177,(R (R Z5140 u39 39) u103 103),Z1177,Z1177⟩,⟨(R Z1865 u108 108),(R (R Z5777 u62 62) u126 126),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2682 49),Z6950,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3884,Z7736,(R u65 Z452 65)⟩,⟨Z1329,(R (R Z5296 u62 62) u126 126),Z1329,Z1329⟩,⟨(R u45 Z2089 45),Z6116,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2858,Z7112,Z2858,Z2858⟩⟩,⟨⟨Z565,Z4843,Z565,Z565⟩,⟨(R u84 Z1456 84),Z5521,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2315 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,Z7332,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3456,(R (R Z7479 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u84 (R u68 Z1029 68) 84),Z5014,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R Z1735 u33 33),Z5692,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2554 113),Z6596,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z305,Z3691,Z7601,Z305⟩,⟨Z1209,(R (R Z5171 u39 39) u103 103),Z1209,Z1209⟩,⟨Z1954,(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),Z1954,Z1954⟩,⟨(R Z2760 u62 62),Z6992,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z496,(R (R Z4749 u62 62) u126 126),Z7767,Z496⟩,⟨Z1355,Z5434,Z1355,Z1355⟩,⟨Z2172,(R (R Z6176 u16 16) u80 80),Z2172,Z2172⟩,⟨Z2881,(R (R Z7192 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4872,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),Z5547,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z6378,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7398 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3503,Z7499,(R u68 Z182 68)⟩,⟨(R Z1091 u81 81),Z5046,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z5725 u39 39) u103 103),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2591 49),Z6885,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3767,Z7652,(R Z349 u103 103)⟩,⟨Z1236,Z5215,Z1236,Z1236⟩,⟨Z1976,(R (R Z5868 u62 62) u126 126),Z1976,Z1976⟩,⟨Z2802,Z7042,Z2802,Z2802⟩⟩,⟨⟨Z512,Z4775,Z7814,Z512⟩,⟨Z1403,Z5458,Z1403,Z1403⟩,⟨Z2229,Z6248,Z2229,Z2229⟩,⟨(R u113 Z2933 113),Z7229,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4906,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5575 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),Z6428,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3260,(R (R Z7417 u16 16) u80 80),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3319,(R (R Z7440 u16 16) u80 80),Z35⟩,⟨(R u84 Z924 84),(R (R Z4964 u62 62) u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1581 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2491 49),Z6486,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z263,Z3589,Z7528,Z263⟩,⟨Z1145,(R (R Z5107 u39 39) u103 103),Z1145,Z1145⟩,⟨Z1830,Z5757,Z1830,Z1830⟩,⟨Z2660,(R (R Z6935 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z392 68),Z3852,Z7696,(R u68 Z392 68)⟩,⟨(R u93 Z1293 93),(R (R Z5266 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2072,Z6086,Z2072,Z2072⟩,⟨Z2844,Z7083,Z2844,Z2844⟩⟩,⟨⟨Z551,Z4819,Z551,Z551⟩,⟨(R u84 Z1444 84),Z5490,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 Z2257 44),(R (R Z6308 u16 16) u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R Z3023 u60 60),Z7307,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3393,(R (R Z7459 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z979,Z5001,Z979,Z979⟩,⟨(R Z1631 u16 16),(R (R Z5664 u39 39) u103 103),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2526 49),Z6548,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z289,Z3641,Z7568,Z289⟩,⟨Z1190,Z5148,Z1190,Z1190⟩,⟨(R u109 Z1917 109),(R (R Z5789 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2714 113),Z6956,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z471,Z4734,Z7742,Z471⟩,⟨Z1335,(R (R Z5305 u62 62) u126 126),Z1335,Z1335⟩,⟨(R u109 Z2116 109),Z6130,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2865,Z7143,Z2865,Z2865⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4851 u39 39) u103 103),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1468 29),Z5527,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3079 124),Z7343,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3464,(R (R Z7484 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u84 (R u68 Z1035 68) 84),Z5023,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1750,Z5704,Z1750,Z1750⟩,⟨(R u113 Z2558 113),Z6616,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3729,Z7619,(R Z322 u39 39)⟩,⟨Z1216,Z5177,Z1216,Z1216⟩,⟨Z1962,(R (R (R (R Z5833 u39 39) u62 62) u103 103) u126 126),Z1962,Z1962⟩,⟨Z2772,Z7004,Z2772,Z2772⟩⟩,⟨⟨Z500,Z4755,Z7782,Z500⟩,⟨Z1359,(R (R Z5441 u62 62) u126 126),Z1359,Z1359⟩,⟨(R Z2183 u108 108),Z6192,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2886,(R (R Z7197 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4877 u39 39) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),Z5552,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6388,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7402 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z3527,Z7503,(R u84 (R u68 Z186 68) 84)⟩,⟨Z1107,Z5058,Z1107,Z1107⟩,⟨Z1799,(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126),Z1799,Z1799⟩,⟨(R u113 Z2612 113),Z6893,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z353,Z3794,Z7658,Z353⟩,⟨(R u84 Z1240 84),Z5224,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2043,(R (R Z6042 u16 16) u80 80),Z2043,Z2043⟩,⟨Z2817,Z7054,Z2817,Z2817⟩⟩,⟨⟨Z519,Z4783,Z519,Z519⟩,⟨Z1408,Z5463,Z1408,Z1408⟩,⟨Z2233,Z6260,Z2233,Z2233⟩,⟨Z2946,Z7251,Z2946,Z2946⟩⟩,⟨⟨Z768,(R (R Z4913 u39 39) u103 103),Z768,Z768⟩,⟨(R u93 Z1531 93),Z5583,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z6440,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3272,(R (R Z7422 u16 16) u80 80),Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3324,(R (R Z7445 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z934 u81 81),Z4972,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1591 93),(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6502,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z270,Z3596,Z7534,Z270⟩,⟨Z1152,(R (R Z5119 u39 39) u103 103),Z1152,Z1152⟩,⟨(R u68 Z1848 68),(R (R Z5762 u39 39) u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,(R (R Z6941 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z406,Z3861,Z7701,Z406⟩,⟨Z1309,Z5281,Z1309,Z1309⟩,⟨Z2076,Z6096,Z2076,Z2076⟩,⟨Z2849,Z7089,Z2849,Z2849⟩⟩,⟨⟨Z557,Z4825,Z557,Z557⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5498,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z6316 u16 16) u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 Z3030 124),Z7311,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3410,(R (R Z7464 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u84 (R u68 Z1018 68) 84),Z5005,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1654,(R (R Z5678 u62 62) u126 126),Z1654,Z1654⟩,⟨(R u49 Z2530 49),Z6560,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z293,Z3647,Z7576,Z293⟩,⟨Z1197,Z5156,Z1197,Z1197⟩,⟨Z1937,(R (R Z5800 u62 62) u126 126),Z1937,Z1937⟩,⟨Z2734,Z6973,Z2734,Z2734⟩⟩,⟨⟨Z479,Z4739,Z7746,Z479⟩,⟨Z1343,Z5419,Z1343,Z1343⟩,⟨(R Z2133 u97 97),Z6140,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2869,Z7159,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z605 68),Z4858,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u29 Z1477 29),(R (R Z5534 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z6350,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3085 124),Z7362,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3489,(R (R Z7488 u16 16) u80 80),(R u68 Z174 68)⟩,⟨(R u29 Z1051 29),(R (R Z5029 u39 39) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1755,Z5713,Z1755,Z1755⟩,⟨(R u49 Z2577 49),Z6660,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z329,Z3756,Z7641,Z329⟩,⟨(R u84 Z1228 84),Z5189,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1967,(R (R Z5841 u62 62) u126 126),Z1967,Z1967⟩,⟨(R Z2781 u126 126),Z7011,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z504,(R (R Z4760 u39 39) u103 103),Z7787,Z504⟩,⟨Z1369,(R (R Z5446 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2187,Z6202,Z2187,Z2187⟩,⟨Z2891,Z7202,Z2891,Z2891⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4882 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),Z6404,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3211,(R (R Z7407 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3534,Z7509,(R u1 Z195 1)⟩,⟨Z1116,Z5072,Z1116,Z1116⟩,⟨(R (R Z1813 u97 97) u103 103),Z5734,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z369,Z3810,Z7663,Z369⟩,⟨(R u84 Z1244 84),Z5234,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2047,Z6050,Z2047,Z2047⟩,⟨Z2828,(R (R Z7068 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z531,Z4803,Z531,Z531⟩,⟨Z1412,Z5469,Z1412,Z1412⟩,⟨(R Z2238 u108 108),Z6278,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2970 u60 60),(R (R Z7293 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z774 u80 80),Z4925,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1553,(R (R Z5596 u62 62) u126 126),Z1553,Z1553⟩,⟨Z2435,Z6454,Z2435,Z2435⟩,⟨(R u124 Z3295 124),(R (R Z7426 u16 16) u80 80),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36299 ok36299)
