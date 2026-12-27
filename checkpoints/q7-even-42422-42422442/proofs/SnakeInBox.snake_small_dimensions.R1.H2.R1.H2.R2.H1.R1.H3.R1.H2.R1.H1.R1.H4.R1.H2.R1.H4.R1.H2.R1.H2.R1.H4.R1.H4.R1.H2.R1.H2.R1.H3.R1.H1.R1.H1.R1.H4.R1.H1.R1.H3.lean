import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260675) (lf 57349) (lf 57349)) (node (lf 127005338427527) (lf 112163071557696) (lf 127005338427527) (lf 127005338427527)) (node (lf 117661167575174) (lf 1130531059751780372) (lf 117661167575174) (lf 117661167575174)) (node (lf 15101272273) (lf 8560172045895129923620) (lf 15101272273) (lf 15101272273))) (node (node (lf 109960827576452) (lf 3178821) (lf 109960827576452) (lf 109960827576452)) (node (lf 131404458746023) (lf 7527046288075924013086) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082829) (lf 1130511270958104632) (lf 114912724082829) (lf 114912724082829)) (lf 1117020816129425608)) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 9372062987713613070400) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610133) (lf 1130534363923857512) (lf 64327403610133) (lf 64327403610133)) (lf 139104933028083)) (node (node (lf 118209782145159) (lf 86871887822876) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094009373) (lf 1071941932593037320) (lf 4094009373) (lf 4094009373)) (node (lf 1117015867454554312) (lf 8560036924712169029644) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 16712130805))) (node (node (node (lf 4630585349) (lf 3195149) (lf 4630585349) (lf 4630585349)) (node (lf 466981) (lf 116561923440716) (lf 466981) (lf 466981)) (node (lf 57729796874309) (lf 1044920335768289302) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726437) (lf 8707836070477622345764) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143932933) (lf 3211601) (lf 42333143932933) (lf 42333143932933)) (node (lf 532497) (lf 7527172396562072010796) (lf 532497) (lf 532497)) (node (lf 5436432399) (lf 1130538758749208632) (lf 5436432399) (lf 5436432399)) (lf 139104127639725)) (node (node (lf 114908697043081) (lf 86871082516496) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653868811560468630) (lf 9298113888429124780108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 6124949611188743929864) (lf 1761367) (lf 1761367)) (lf 9298276040563618513108)) (node (node (lf 10478164980977407000588) (lf 109961766567966) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523358271) (lf 1130511268005314572) (lf 8523358271) (lf 8523358271)) (node (lf 1728715) (lf 6789140487533087719438) (lf 1728715) (lf 1728715)) (lf 16712016057))) (node (node (node (lf 1006706695) (lf 3490077) (lf 1006706695) (lf 1006706695)) (node (lf 15772016811) (lf 139652339056726) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 891802894427799588) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 8560226100085774745656) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 3375457) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337380) (lf 9371765740242601426990) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223377) (lf 1130517868967493702) (lf 6510223377) (lf 6510223377)) (lf 13503584176538450182190)) (node (node (lf 29139004465171) (lf 9150287701274697891856) (lf 29139004465171) (lf 29139004465171)) (node (lf 1116998273120780468) (lf 9298276023513268551766) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135804116066455) (lf 7231871349203642138632) (lf 135804116066455) (lf 135804116066455)) (lf 136905775538391)) (node (node (lf 8191210140077751713934) (lf 1409068) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 738675560569667598) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 7969930266636251168782) (lf 15101305037) (lf 15101305037)) (lf 16980484285))) (node (node (node (lf 13355835527) (lf 3244331) (lf 13355835527) (lf 13355835527)) (node (lf 1062944631225090188) (lf 9371765730346996776988) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262138234951729288) (lf 1130511269750145062) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 8560262142076933308496) (lf 15638257831) (lf 15638257831))) (node (node (lf 2080497671) (lf 3178861) (lf 2080497671) (lf 2080497671)) (node (lf 134702859460757) (lf 7527172400960118521908) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 1130531063778312272) (lf 5839167571) (lf 5839167571)) (lf 16577880243)) (node (node (lf 954862087049461892) (lf 105562780467216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056383) (lf 747682759421771784) (lf 2056383) (lf 2056383)) (node (lf 66526963769417) (lf 8560181037701221892104) (lf 66526963769417) (lf 66526963769417)) (lf 9372063017957968232630)) (node (node (lf 1351717) (lf 117659824472116) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1130533258372415502) (lf 117111747289221) (lf 117111747289221)) (node (lf 778271) (lf 8707836062781040951318) (lf 778271) (lf 778271)) (lf 17114603713)))) (node (node (node (node (lf 1161938600137375748) (lf 3326211) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 126456052375686) (lf 1572928) (lf 126456052375686) (lf 126456052375686)) (node (lf 1646665) (lf 1130534358286712852) (lf 1646665) (lf 1646665)) (node (lf 942181) (lf 8560181053094384680996) (lf 942181) (lf 942181))) (node (node (lf 9597722763) (lf 3293509) (lf 9597722763) (lf 9597722763)) (node (lf 1071952929991475342) (lf 95668115193886) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306155323589) (lf 1130517868027969592) (lf 130306155323589) (lf 130306155323589)) (lf 16040960235)) (node (node (lf 1140973577) (lf 3391869) (lf 1140973577) (lf 1140973577)) (node (lf 135802102669463) (lf 9298077857433082495048) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510599237829) (lf 1130538761970434152) (lf 121510599237829) (lf 121510599237829)) (lf 139104664576181)) (node (node (lf 963870385950048390) (lf 105563585773596) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559213) (lf 1107970729612066824) (lf 12953559213) (lf 12953559213)) (node (lf 778323) (lf 7969930265536739541004) (lf 778323) (lf 778323)) (lf 16712130777))) (node (node (node (lf 4630814725) (lf 3211535) (lf 4630814725) (lf 4630814725)) (node (lf 7046733833) (lf 138552156323916) (lf 7046733833) (lf 7046733833)) (node (lf 57729259970569) (lf 1071941933532561430) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 9076861023945032040484) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 3391829) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 7896125292435443646508) (lf 12282405043) (lf 12282405043)) (node (lf 7449747471) (lf 1130517868833275972) (lf 7449747471) (lf 7449747471)) (lf 130307497500845)) (node (node (lf 1204243) (lf 100065222246416) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 138552156323916) (lf 4362543159) (lf 4362543159)) (node (lf 65426915254295) (lf 6124958618387998687240) (lf 65426915254295) (lf 65426915254295)) (lf 2023543)) (node (node (lf 12684861589) (lf 1294366) (lf 12684861589) (lf 12684861589)) (node (lf 8523341871) (lf 1130517865075179532) (lf 8523341871) (lf 8523341871)) (node (lf 1663131) (lf 7969732108252646506510) (lf 1663131) (lf 1663131)) (lf 1024123))) (node (node (node (lf 1543626759) (lf 3440927) (lf 1543626759) (lf 1543626759)) (node (lf 24741897609229) (lf 2064508) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 972867689868099620) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 7674737355146901635140) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552966797) (lf 3514795) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973740197) (lf 9150449847353957941294) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396644407632368042000) (lf 1130531063107223622) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1144045712696983726)) (node (node (lf 10182981046450943836164) (lf 7379472327789397770256) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516157) (lf 85221278965768) (lf 516157) (lf 516157)) (node (lf 9076770979996205891734) (lf 9002758780282980319240) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905775440087)) (node (node (lf 12953313425) (lf 98967723868206) (lf 12953313425) (lf 12953313425)) (node (lf 1581241) (lf 828747553117241358) (lf 1581241) (lf 1581241)) (node (lf 16980353229) (lf 9076861011850404134926) (lf 16980353229) (lf 16980353229)) (lf 69826975227999))) (node (node (node (lf 7305658333200028598407) (lf 3473717) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 9298059818845317169180) (lf 1433647) (lf 1433647)) (node (lf 630859) (lf 1130517866820010022) (lf 630859) (lf 630859)) (node (lf 16577781959) (lf 9076861048134287851600) (lf 16577781959) (lf 16577781959))) (node (node (lf 96216999387275) (lf 3342701) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759956) (lf 112162266251316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 1130537660848177232) (lf 16309199059) (lf 16309199059)) (lf 68727597867123)) (node (node (lf 30238650327059) (lf 7896125277042280857616) (lf 30238650327059) (lf 30238650327059)) (node (lf 1400987) (lf 882790748243132424) (lf 1400987) (lf 1400987)) (node (lf 123709622509781) (lf 9076734907762302648328) (lf 123709622509781) (lf 123709622509781)) (lf 2039929)) (node (node (lf 125906229502117) (lf 139650057355316) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649892996) (lf 738675560972320788) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 14967038111) (lf 7674593222366639472676) (lf 14967038111) (lf 14967038111)) (lf 16711950529)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 2617548809) (lf 112163608428616) (lf 2617548809) (lf 2617548809)) (node (lf 40136939708425) (lf 1130494776001740822) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 9076689887159191650340) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3260743) (lf 13624270987) (lf 13624270987)) (node (lf 4362461229) (lf 138549069316126) (lf 4362461229) (lf 4362461229)) (node (lf 130306960629957) (lf 1130531062167699512) (lf 130306960629957) (lf 130306960629957)) (lf 9224444023324234301610)) (node (node (lf 5435957257) (lf 3539325) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 9298113886230101524552) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330671253) (lf 1130537662727225452) (lf 121510330671253) (lf 121510330671253)) (lf 139104933028021)) (node (node (lf 253979) (lf 117658213859356) (lf 253979) (lf 253979)) (node (lf 16980091061) (lf 1130484879725854732) (lf 16980091061) (lf 16980091061)) (node (lf 1810643) (lf 8707836057283482812428) (lf 1810643) (lf 1810643)) (lf 136905775325369))) (node (node (node (lf 13221568645) (lf 3277077) (lf 13221568645) (lf 13221568645)) (node (lf 7046897673) (lf 1736788) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745161) (lf 747687708499165220) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906709733) (lf 8560118003799113007142) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049483) (lf 3211609) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 9298077842039919706156) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879407054918) (lf 1130531062973005892) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 1067481769849749676)) (node (node (lf 3422740499) (lf 116557896908816) (lf 3422740499) (lf 3422740499)) (node (lf 66524816023605) (lf 9150548947436481200212) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441748119) (lf 7674512142180183867400) (lf 119311441748119) (lf 119311441748119)) (lf 66528440148023)) (node (node (lf 1302559) (lf 95669054717996) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 1130531059214909452) (lf 12953575583) (lf 12953575583)) (node (lf 8389402717) (lf 9002749776382260445198) (lf 8389402717) (lf 8389402717)) (lf 2056435))) (node (node (node (lf 4764917767) (lf 3309861) (lf 4764917767) (lf 4764917767)) (node (lf 7315234829) (lf 139654889193596) (lf 7315234829) (lf 7315234829)) (node (lf 128106595131529) (lf 1062939682415673380) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986864231) (lf 8560226106682844512324) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046286980976582794) (lf 3228003) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702322573477) (lf 7822338317239982850094) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085524113) (lf 1130534361642156102) (lf 123709085524113) (lf 123709085524113)) (lf 1144045712696983726)) (node (node (lf 117110136283283) (lf 7379481334988652527632) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564861) (lf 698136016694919176) (lf 1564861) (lf 1564861)) (node (lf 53332287348821) (lf 7969822176946659196936) (lf 53332287348821) (lf 53332287348821)) (lf 140204310421687)) (node (node (lf 15100780689) (lf 117659421818926) (lf 15100780689) (lf 15100780689)) (node (lf 11953940561512800755716) (lf 1130512367651176462) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1826911) (lf 9002947938064399990804) (lf 1826911) (lf 1826911)) (lf 17114783983))) (node (node (node (lf 9740205138888510980100) (lf 3506491) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 116558702215196) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 1130531060959739942) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 9076897092324469669996) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3195253) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 109963377180726) (lf 1499191) (lf 1499191)) (node (lf 1089988771796639890) (lf 1062968269717995608) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 68727597867061)) (node (node (lf 10256777044239291965446) (lf 117657408552976) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548349) (lf 936833943771676680) (lf 1548349) (lf 1548349)) (node (lf 136904298930391) (lf 6051171644292049518604) (lf 136904298930391) (lf 136904298930391)) (lf 66528440295513)) (node (node (lf 125356406571173) (lf 116560447045686) (lf 125356406571173) (lf 125356406571173)) (node (lf 5839069255) (lf 828747553519894548) (lf 5839069255) (lf 5839069255)) (node (lf 12986944728738600517712) (lf 9002758795676143108132) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139654889996480)))) (node (node (node (node (lf 1089541) (lf 3211529) (lf 1089541) (lf 1089541)) (node (lf 860199) (lf 1638472) (lf 860199) (lf 860199)) (node (lf 57730333745223) (lf 891797948437413910) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990887) (lf 8781587017975575740452) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932939) (lf 3457357) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362461201) (lf 95669054717996) (lf 4362461201) (lf 4362461201)) (node (lf 8707800064226900869260) (lf 1130534360702631992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68726792233005)) (node (node (lf 9731956873) (lf 3473791) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925158) (lf 138551887888456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 1130537662861443182) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664461525)) (node (node (lf 1269899) (lf 139648446742556) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 747682759690207244) (lf 1564735) (lf 1564735)) (node (lf 1827027) (lf 7674512145478718750734) (lf 1827027) (lf 1827027)) (lf 136905641238745))) (node (node (node (lf 11074183301) (lf 3326231) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 123159664394326) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 882795697320525860) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 8560262118987189125158) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743109) (lf 3359067) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579221) (lf 9372080991117006307372) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712209) (lf 1130534361507938372) (lf 1712209) (lf 1712209)) (lf 8523735147)) (node (node (lf 12013723795) (lf 138548129792016) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297269) (lf 138552693194836) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804250415255) (lf 7969732104954111623176) (lf 135804250415255) (lf 135804250415255)) (lf 113038991888536552793096246)) (node (node (lf 12819095703) (lf 109962706092076) (lf 12819095703) (lf 12819095703)) (node (lf 17114325175) (lf 1098963530625744908) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 7674674275065304383502) (lf 8389369933) (lf 8389369933)) (lf 14020088513050675216444))) (node (node (node (lf 11208302727) (lf 3260711) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884133) (lf 94568469331996) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906121) (lf 1130538757407031332) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 8560226107782356140102) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603766799) (lf 3211625) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973625493) (lf 117659421818926) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329734800) (lf 1130538759688732742) (lf 123159329734800) (lf 123159329734800)) (lf 16577896691)) (node (node (lf 117110136283269) (lf 9371756716550672252944) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056381) (lf 698140414741495816) (lf 2056381) (lf 2056381)) (node (lf 66526426882121) (lf 7969876220142187741192) (lf 66526426882121) (lf 66526426882121)) (lf 140204310192311)) (node (node (lf 123155906789520) (lf 139649654702126) (lf 123155906789520) (lf 123155906789520)) (node (lf 125907840344261) (lf 1130522263255973902) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338079) (lf 7969732112650693017622) (lf 6510338079) (lf 6510338079)) (lf 17114833121))) (node (node (node (lf 900799099506311300) (lf 3440961) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 96218744414351) (lf 9298122869240100470812) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 1098969578946330662) (lf 59928551661581) (lf 59928551661581)) (lf 136904835899593)) (node (node (lf 783705509597364358) (lf 3252619) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424633258007) (lf 112163071557696) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158293) (lf 1130538760896692312) (lf 64327135158293) (lf 64327135158293)) (lf 112434676557187077582389332)) (node (node (lf 118209782145171) (lf 138548129792016) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389140541) (lf 1044920334828765192) (lf 8389140541) (lf 8389140541)) (node (lf 1008925627905638600) (lf 7969669056758351577100) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 66528306077753)) (node (node (lf 1368103) (lf 136351656640566) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1130512368053829652) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401457315920) (lf 8560118002699601379364) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 100067236438150) (lf 116561118134336) (lf 100067236438150) (lf 100067236438150)) (node (lf 126457260597382) (lf 1062934734143586324) (lf 126457260597382) (lf 126457260597382)) (node (lf 1843417) (lf 9076680879959936892964) (lf 1843417) (lf 1843417))) (node (node (lf 1006739467) (lf 3195205) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 7895981169550786134046) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 891813891691561016) (lf 130305886871749) (lf 130305886871749)) (lf 136355080093896)) (node (node (lf 9346855575561) (lf 3187075) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015777091751) (lf 9372081002112122585152) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 1099005862830047336) (lf 64327135043605) (lf 64327135043605)) (lf 136905641320661)) (node (node (lf 819742003734659206) (lf 94568469331996) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107757) (lf 1130534357481406472) (lf 8389107757) (lf 8389107757)) (node (lf 778333) (lf 7674674273965792755724) (lf 778333) (lf 778333)) (lf 136905775554793))) (node (node (node (lf 1409392645) (lf 3244301) (lf 1409392645) (lf 1409392645)) (node (lf 303113) (lf 117661435084876) (lf 303113) (lf 303113)) (node (lf 44535120437257) (lf 1130531059885998102) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852597349) (lf 9076770951952484466724) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217805837) (lf 3244369) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369129474180087824) (lf 7896107278036934131756) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 7449747527) (lf 891820488761327684) (lf 7449747527) (lf 7449747527)) (lf 130307900154029)) (node (node (lf 14026940557) (lf 94567664025616) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 9371900864724097204300) (lf 1515577) (lf 1515577)) (node (lf 48934106587207) (lf 7674476113383164837896) (lf 48934106587207) (lf 48934106587207)) (lf 9298276040563618513076)) (node (node (lf 10478164998020038606868) (lf 112160789856286) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309023) (lf 891797947766325260) (lf 4228309023) (lf 4228309023)) (node (lf 2056403) (lf 7231862345302922264590) (lf 2056403) (lf 2056403)) (lf 16711884985))) (node (node (node (lf 1543577607) (lf 3522845) (lf 1543577607) (lf 1543577607)) (node (lf 1053937981860438154) (lf 1835104) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119310502125705) (lf 1130512369127571492) (lf 119310502125705) (lf 119310502125705)) (node (lf 15369543845) (lf 9002947957855609290808) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 3408225) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337364) (lf 7379562416274619760686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 972886381565771846) (lf 53331750395977) (lf 53331750395977)) (lf 140203773485231)) (node (node (lf 46731190509587) (lf 9371648630159615164432) (lf 46731190509587) (lf 46731190509587)) (node (lf 136351858475188) (lf 136354475212896) (lf 136351858475188) (lf 136351858475188)) (node (lf 9076798002144061571270) (lf 7674593206973476683784) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905775538359)) (node (node (lf 10671595665) (lf 136350985551916) (lf 10671595665) (lf 10671595665)) (node (lf 1441187619047702584) (lf 1130493675953225742) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832804045) (lf 8560226076996030562318) (lf 14832804045) (lf 14832804045)) (lf 139104664527037))) (node (node (node (lf 11208417415) (lf 3326257) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674252) (lf 105563585773596) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262142083443769480) (lf 891803996086911014) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 9002983999846767853648) (lf 16577847527) (lf 16577847527))) (node (node (lf 3154370575) (lf 3195245) (lf 3154370575) (lf 3154370575)) (node (lf 134702322458773) (lf 7822320306140008218676) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704933395) (lf 1062963871671484496) (lf 5704933395) (lf 5704933395)) (lf 16309182643)) (node (node (lf 7822230220957683957892) (lf 7527172381168909221904) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466539) (lf 1130494775062216712) (lf 1466539) (lf 1466539)) (node (lf 103972048137830297584173128) (lf 7969930263337716285448) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 9150697582724241866934)) (node (node (lf 3557138469) (lf 1474612) (lf 3557138469) (lf 3557138469)) (node (lf 125907840311429) (lf 1071941932995690510) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523603999) (lf 9076861016248450646038) (lf 8523603999) (lf 8523603999)) (lf 16980582625)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 136352327729216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120453701) (lf 1130537656821645332) (lf 44535120453701) (lf 44535120453701)) (node (lf 942183) (lf 8707755005684329529380) (lf 942183) (lf 942183))) (node (node (lf 11476770955) (lf 3162439) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 9298077834343338311710) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724033677) (lf 972878684984377400) (lf 114912724033677) (lf 114912724033677)) (lf 15906726091)) (node (node (lf 5435957263) (lf 3416479) (lf 5435957263) (lf 5435957263)) (node (lf 100617327796375) (lf 7896161336625625464904) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771141) (lf 1071986464089030764) (lf 134704738771141) (lf 134704738771141)) (lf 134706483601589)) (node (node (lf 963870386419851398) (lf 109961632350236) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980123837) (lf 1130538755527983112) (lf 16980123837) (lf 16980123837)) (node (lf 778315) (lf 8707800028486463782924) (lf 778315) (lf 778315)) (lf 16712130745))) (node (node (node (lf 9463472261) (lf 3244303) (lf 9463472261) (lf 9463472261)) (node (lf 466953) (lf 139651667968076) (lf 466953) (lf 466953)) (node (lf 57730333810761) (lf 1130534358420930582) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693605) (lf 7231952430489609371686) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321394720907) (lf 3539285) (lf 86321394720907) (lf 86321394720907)) (node (lf 12148170899) (lf 8265060173910305767468) (lf 12148170899) (lf 12148170899)) (node (lf 5033746447) (lf 972885282054144068) (lf 5033746447) (lf 5033746447)) (lf 139104127393965)) (node (node (lf 1543675923) (lf 105562780467216) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023607) (lf 139651667968076) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426781003799) (lf 7674485120582419595272) (lf 65426781003799) (lf 65426781003799)) (lf 66528440377431)) (node (node (lf 14832345229) (lf 136350046027806) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 972862741059141644) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956932425629850) (lf 8560027918612425900046) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1040507))) (node (node (node (lf 2617368583) (lf 3490079) (lf 2617368583) (lf 2617368583)) (node (lf 3020201997) (lf 2080894) (lf 3020201997) (lf 3020201997)) (node (lf 114912455598217) (lf 1130522264732368932) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986815079) (lf 7969885260326791331908) (lf 7986815079) (lf 7986815079))) (node (node (lf 6346382602072256233604) (lf 3539297) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973740181) (lf 9298023799943902789678) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 1062958374113345606) (lf 123709085556937) (lf 123709085556937)) (lf 131407344877742)) (node (node (lf 10182981059645083369476) (lf 7527046280379342618640) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516147) (lf 108862054031430) (lf 516147) (lf 516147)) (node (lf 9076798002144061472918) (lf 7231952413996934955016) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905775440055)) (node (node (lf 15100797073) (lf 105564793733166) (lf 15100797073) (lf 15100797073)) (node (lf 1613893) (lf 882790748645785614) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 7305649324896429572116) (lf 14832738461) (lf 14832738461)) (lf 14093884496544902529118))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 3154436111) (lf 7822338307344378200092) (lf 3154436111) (lf 3154436111)) (node (lf 15772262603) (lf 972868789379727398) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 9076861052532334362712) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365063) (lf 3162479) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002839869819446395028) (lf 9298077846437966217268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 1130538760359821392) (lf 14295916691) (lf 14295916691)) (lf 68727329415253)) (node (node (lf 47832447049751) (lf 112159850332176) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 1130511267736879112) (lf 2056363) (lf 2056363)) (node (lf 119311441764553) (lf 8560262102494514708488) (lf 119311441764553) (lf 119311441764553)) (lf 66528440393833)) (node (node (lf 125905692565637) (lf 105565330604086) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276696404100) (lf 1130493676355878932) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 17114587295) (lf 7969741127546529169444) (lf 17114587295) (lf 17114587295)) (lf 139654890193120)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 7046750245) (lf 116561655005256) (lf 7046750245) (lf 7046750245)) (node (lf 48933703852103) (lf 828747553654112278) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925349) (lf 7969930278730879074340) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154485265) (lf 139648580960286) (lf 3154485265) (lf 3154485265)) (node (lf 130305886822541) (lf 1062950677531951160) (lf 130305886822541) (lf 130305886822541)) (lf 1941613)) (node (node (lf 10035389073414974177288) (lf 3359103) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802505322663) (lf 117661166649416) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 1108015261108060268) (lf 134704470204565) (lf 134704470204565)) (lf 136905641205973)) (node (node (lf 1286299) (lf 1277980) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 698140415009931276) (lf 12684992669) (lf 12684992669)) (node (lf 1810635) (lf 9076770938758344933388) (lf 1810635) (lf 1810635)) (lf 16712114409))) (node (node (node (lf 10000375941) (lf 3162391) (lf 10000375941) (lf 10000375941)) (node (lf 10920940896786177097736) (lf 136353669906516) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 114912455614661) (lf 1130494776941264932) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 7674728331454972461094) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479093899) (lf 3277145) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308920467) (lf 9371864818334892130348) (lf 16308920467) (lf 16308920467)) (node (lf 12322848423588385046542) (lf 1062957274601717828) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1135037413930401964)) (node (node (lf 10134659219) (lf 117657408552976) (lf 10134659219) (lf 10134659219)) (node (lf 8120639541) (lf 9298122900026426048596) (lf 8120639541) (lf 8120639541)) (node (lf 122610110881943) (lf 8559964864919107715080) (lf 122610110881943) (lf 122610110881943)) (lf 69826975260759)) (node (node (lf 10551960982613777399830) (lf 98967589650476) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 1062934733606715404) (lf 17114341567) (lf 17114341567)) (node (lf 6510321693) (lf 9076536752677232869390) (lf 6510321693) (lf 6510321693)) (lf 2056427))) (node (node (node (lf 4765048839) (lf 3162407) (lf 4765048839) (lf 4765048839)) (node (lf 95119232770189) (lf 86871887822876) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668971721) (lf 1130533259848810532) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927751) (lf 8560262135479863541828) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046286980775231620) (lf 3309923) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322573461) (lf 112161863598126) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 1098987171132375110) (lf 123159329734856) (lf 123159329734856)) (lf 1990771)) (node (node (lf 99516339626117) (lf 95667175669776) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 1130481580922486792) (lf 1548467) (lf 1548467)) (node (lf 66526426882133) (lf 8560117987306438590472) (lf 66526426882133) (lf 66526426882133)) (lf 135805995245751)) (node (node (lf 15101075613) (lf 1425454) (lf 15101075613) (lf 15101075613)) (node (lf 11953940565910847266820) (lf 936833944174329870) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6510338135) (lf 9076861015148939018260) (lf 6510338135) (lf 6510338135)) (lf 17114718431))) (node (node (node (lf 110510650499207) (lf 3350935) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049810447) (lf 9298113862040845713436) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162629) (lf 1062940781927301158) (lf 59928820162629) (lf 59928820162629)) (lf 8121032777)) (node (node (lf 96217938911367) (lf 3309941) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772698647) (lf 116560447045686) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 1130533263338471512) (lf 1744981) (lf 1744981)) (lf 66528305913909)) (node (node (lf 84023517546408279781031942) (lf 9298122862643030704144) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575925) (lf 1130517864806744072) (lf 4362575925) (lf 4362575925)) (node (lf 136903762043081) (lf 7674485122781442850828) (lf 136903762043081) (lf 136903762043081)) (lf 66528440295481)) (node (node (lf 125355869642884) (lf 117659958689846) (lf 125355869642884) (lf 125355869642884)) (node (lf 6912925767) (lf 1130504671472320532) (lf 6912925767) (lf 6912925767)) (node (lf 12986944728738600517712) (lf 7305739405685070168100) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139654621561024)))) (node (node (node (node (lf 872488965) (lf 3260681) (lf 872488965) (lf 872488965)) (node (lf 3825524745) (lf 136352864600136) (lf 3825524745) (lf 3825524745)) (node (lf 48933166964745) (lf 1130512368188047382) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990891) (lf 9002947946860493013028) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 3359055) (lf 24740957921293) (lf 24740957921293)) (node (lf 532525) (lf 7822230229749414133804) (lf 532525) (lf 532525)) (node (lf 8707854109071898132620) (lf 1098979474550980664) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13429788191944845590604)) (node (node (lf 114908697059465) (lf 3506559) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651925142) (lf 139651399532616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 1130538762373087342) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664461493)) (node (node (lf 1286173) (lf 94568603549726) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 1130494775330652172) (lf 4362592311) (lf 4362592311)) (node (lf 1827019) (lf 6051207674188580175886) (lf 1827019) (lf 1827019)) (lf 136905641238713))) (node (node (node (lf 13221666949) (lf 3375389) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 1753174) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013063) (lf 1130511269615927332) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676933) (lf 9003056034351061729318) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787525) (lf 3391835) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864341) (lf 7084360467899201519662) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223437) (lf 1130537660042870852) (lf 6510223437) (lf 6510223437)) (lf 7449960495)) (node (node (lf 14161207443) (lf 139647641436176) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 139652204838996) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116164807) (lf 8560027915313891016712) (lf 135804116164807) (lf 135804116164807)) (lf 113039213253971785714155574)) (node (node (lf 14966579351) (lf 112161729380396) (lf 14966579351) (lf 14966579351)) (node (lf 12819226783) (lf 1130537656284774412) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 7969822180245194080270) (lf 6241755165) (lf 6241755165)) (lf 14020088513050138345532))) (node (node (node (lf 13355786375) (lf 3309863) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 7379508363183486566428) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769540) (lf 828753601303609382) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 8560262136579375169606) (lf 16040927463) (lf 16040927463))) (node (node (lf 2080514063) (lf 3228009) (lf 2080514063) (lf 2080514063)) (node (lf 134702591025317) (lf 139649654702126) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329702032) (lf 972891879123910736) (lf 123159329702032) (lf 123159329702032)) (lf 16443662547)) (node (node (lf 810733704834072708) (lf 100065222246416) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564851) (lf 1130485978969063432) (lf 1564851) (lf 1564851)) (node (lf 53332287332425) (lf 8560172030501967134728) (lf 53332287332425) (lf 53332287332425)) (lf 135805189939383)) (node (node (lf 123158188507292) (lf 100067638165556) (lf 123158188507292) (lf 123158188507292)) (node (lf 112713432342661) (lf 1044920335231418382) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604055) (lf 9076536757075279380502) (lf 8523604055) (lf 8523604055)) (lf 17114833089))) (node (node (node (lf 900799099506311300) (lf 3506497) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403384971431) (lf 139648446742556) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947140) (lf 1130537658029604902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1117020816129425608)) (node (node (lf 783713206245908618) (lf 3277175) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424633159703) (lf 116561118134336) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133264076869) (lf 1062977065811017832) (lf 51133264076869) (lf 51133264076869)) (lf 112434676557187077582258228)) (node (node (lf 100615985488007) (lf 139647641436176) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 1130531058946473992) (lf 4094074925) (lf 4094074925)) (node (lf 1117015867454570708) (lf 7305649320498383061004) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 66528305946681)) (node (node (lf 10847144912193109417990) (lf 138550679928886) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118210990497927) (lf 1130517865612050452) (lf 118210990497927) (lf 118210990497927)) (node (lf 1585320401323098192) (lf 7305793448880598712356) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3195139))))) (node (node (node (node (node (lf 155655) (lf 3293443) (lf 155655) (lf 155655)) (node (lf 126456052433063) (lf 117660629778496) (lf 126456052433063) (lf 126456052433063)) (node (lf 1035945575462789254) (lf 1130533258775068692) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1843409) (lf 7674737337554715590692) (lf 1843409) (lf 1843409))) (node (node (lf 5033271307) (lf 3227973) (lf 5033271307) (lf 5033271307)) (node (lf 855780147877691534) (lf 9297933719155262193694) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 112713566560397) (lf 1130512370469748792) (lf 112713566560397) (lf 112713566560397)) (lf 136355080077512)) (node (node (lf 1140973581) (lf 3219847) (lf 1140973581) (lf 1140973581)) (node (lf 101717107859607) (lf 7822338331533634011208) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 1130537662458789992) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641320629)) (node (node (lf 963857191810515078) (lf 95667980976156) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107741) (lf 1098963530357309448) (lf 8389107741) (lf 8389107741)) (node (lf 761939) (lf 7969822179145682452492) (lf 761939) (lf 761939)) (lf 136905775554745))) (node (node (node (lf 4630618117) (lf 3293453) (lf 4630618117) (lf 4630618117)) (node (lf 860197) (lf 1671244) (lf 860197) (lf 860197)) (node (lf 57730333745221) (lf 1062934734277804054) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258181) (lf 8781695104366632828964) (lf 7047258181) (lf 7047258181))) (node (node (lf 80999653353768227677749252) (lf 3293523) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 109962706092076) (lf 1466419) (lf 1466419)) (node (lf 5436399631) (lf 1130512371275055172) (lf 5436399631) (lf 5436399631)) (lf 139104127590605)) (node (node (lf 14026940553) (lf 95667175669776) (lf 14026940553) (lf 14026940553)) (node (lf 35737953558581) (lf 117661435084876) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254343) (lf 7969624018563054534664) (lf 65426915254343) (lf 65426915254343)) (lf 9150688575524852891828)) (node (node (lf 10478164998020038606860) (lf 116558836432926) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341879) (lf 1130512367516958732) (lf 8523341879) (lf 8523341879)) (node (lf 1728667) (lf 7305649321597894688782) (lf 1728667) (lf 1728667)) (lf 136904835801273))) (node (node (node (lf 2617319431) (lf 3359007) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 936838892849070116) (lf 128106595147913) (lf 128106595147913)) (node (lf 9003074085041038983332) (lf 8560262128882793775160) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112710479093893) (lf 3440993) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568007182266614972436) (lf 7527136368864564609070) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53331750395921) (lf 1130522267014070342) (lf 53331750395921) (lf 53331750395921)) (lf 140203773452463)) (node (node (lf 29139004465157) (lf 7895918111459421437968) (lf 29139004465157) (lf 29139004465157)) (node (lf 136352328261814) (lf 139654620758136) (lf 136352328261814) (lf 136352328261814)) (node (lf 8191327264458147414166) (lf 7969741112153366380552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204444672215)) (node (node (lf 12953313437) (lf 138550008840236) (lf 12953313437) (lf 12953313437)) (node (lf 1581247) (lf 747682759824424974) (lf 1581247) (lf 1581247)) (node (lf 16980353237) (lf 9002947934765865107470) (lf 16980353237) (lf 16980353237)) (lf 9335178535360133824700))) (node (node (node (lf 13355901063) (lf 3391797) (lf 13355901063) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 7527172387765978988572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443753096) (lf 1130512369261789222) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 9076770976141740277840) (lf 16040911047) (lf 16040911047))) (node (node (lf 81604190059559036492267526) (lf 3244397) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 6936804533563976614036) (lf 109963242962996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12470512451469814947858) (lf 1130533262801600592) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 9224480056519836713138)) (node (node (lf 954862087519248516) (lf 109960827043856) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1466523) (lf 828747552714588168) (lf 1466523) (lf 1466523)) (node (lf 12691900403601495457864) (lf 8560226073697495678984) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 9372063017957162926262)) (node (node (lf 10773348927599370608644) (lf 136351522422836) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1026937276964864197) (lf 1130534357884059662) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15101321431) (lf 6789149506826970382372) (lf 15101321431) (lf 15101321431)) (lf 16980582593)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 319525) (lf 138551351017536) (lf 319525) (lf 319525)) (node (lf 48933166964805) (lf 738675561106538518) (lf 48933166964805) (lf 48933166964805)) (node (lf 942187) (lf 8781541981979301953572) (lf 942187) (lf 942187))) (node (node (lf 13624254603) (lf 3211591) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 9371909846634584522782) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306960662733) (lf 1130522266074546232) (lf 130306960662733) (lf 130306960662733)) (lf 15906726059)) (node (node (lf 1140957193) (lf 3473789) (lf 1140957193) (lf 1140957193)) (node (lf 135801968418983) (lf 116561655005256) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307415701) (lf 1130534364192292972) (lf 119311307415701) (lf 119311307415701)) (lf 139104933028069)) (node (node (lf 1269787) (lf 112160655638556) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 698136016963354636) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608356753915930) (lf 9002947933666353479692) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775456473))) (node (node (node (lf 10000343173) (lf 3522833) (lf 10000343173) (lf 10000343173)) (node (lf 860217) (lf 117661971955796) (lf 860217) (lf 860217)) (node (lf 48933703852041) (lf 1130537656955863062) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564549) (lf 7674674288259443916838) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743115) (lf 3424599) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308936883) (lf 112161729380396) (lf 16308936883) (lf 16308936883)) (node (lf 7449698319) (lf 1130522266879852612) (lf 7449698319) (lf 7449698319)) (lf 1135037413930598604)) (node (node (lf 3422724115) (lf 109960827043856) (lf 3422724115) (lf 3422724115)) (node (lf 8120639543) (lf 9372062994310682837068) (lf 8120639543) (lf 8120639543)) (node (lf 65426780905495) (lf 7969633025762309292040) (lf 65426780905495) (lf 65426780905495)) (lf 69827109511255)) (node (node (lf 103914386137229) (lf 138549069316126) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575607) (lf 1130522263121756172) (lf 12953575607) (lf 12953575607)) (node (lf 6510321749) (lf 8707601871202370748430) (lf 6510321749) (lf 6510321749)) (lf 2072827))) (node (node (node (lf 4764852231) (lf 3178789) (lf 4764852231) (lf 4764852231)) (node (lf 7315234853) (lf 138555109113976) (lf 7315234853) (lf 7315234853)) (node (lf 128107668906181) (lf 1044925283906158628) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 8560181070686570725444) (lf 7047274567) (lf 7047274567))) (node (node (lf 7526974222789667537028) (lf 3162467) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702591025331) (lf 7896107279136445759534) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912724066449) (lf 1130533262130511942) (lf 114912724066449) (lf 114912724066449)) (lf 139654017663150)) (node (node (lf 99516339626131) (lf 94567664025616) (lf 99516339626131) (lf 99516339626131)) (node (lf 1007679) (lf 698134917183275016) (lf 1007679) (lf 1007679)) (node (lf 9076798001593970114710) (lf 7305739390291907379208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905775308983)) (node (node (lf 15101075615) (lf 112161863598126) (lf 15101075615) (lf 15101075615)) (node (lf 11953940565911115726917) (lf 1130511268139532302) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16980353181) (lf 7674584206371291693076) (lf 16980353181) (lf 16980353181)) (lf 14093884496544902398014))) (node (node (node (lf 1140924423) (lf 3359035) (lf 1140924423) (lf 1140924423)) (node (lf 7449468967) (lf 9298077833243826683932) (lf 7449468967) (lf 7449468967)) (node (lf 13758980235) (lf 1130522264866586662) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 9076861061328427384936) (lf 15503777959) (lf 15503777959))) (node (node (lf 96216999387271) (lf 3285391) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857884217955877012) (lf 9150548929844295155764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 1044953871208480856) (lf 16309215443) (lf 16309215443)) (lf 68727329415221)) (node (node (lf 10256777031044682629126) (lf 7896161305839299887120) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056347) (lf 891797947497889800) (lf 2056347) (lf 2056347)) (node (lf 136903762043093) (lf 9003056017858387312648) (lf 136903762043093) (lf 136903762043093)) (lf 66528440393817)) (node (node (lf 125906229436549) (lf 109963377180726) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964839556) (lf 747682760227078164) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1843297) (lf 8560036937906308562980) (lf 1843297) (lf 1843297)) (lf 139654890193088)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 466983) (lf 117661166649416) (lf 466983) (lf 466983)) (node (lf 57729796874311) (lf 1130504671606538262) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990885) (lf 8560226089090658467876) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 3342663) (lf 1155085) (lf 1155085)) (node (lf 532527) (lf 9372080983420424912926) (lf 532527) (lf 532527)) (node (lf 8707854109071898132676) (lf 1130533261190987832) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68726792478797)) (node (node (lf 79724190736521) (lf 3383707) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968320663) (lf 123158724870216) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834406084) (lf 1130538762238869612) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905641205941)) (node (node (lf 1302683) (lf 136349911810076) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 738675560435449868) (lf 16980091053) (lf 16980091053)) (node (lf 2056413) (lf 9076861010750892507148) (lf 2056413) (lf 2056413)) (lf 16712114393))) (node (node (node (lf 11074117765) (lf 3211543) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 138552693194836) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 828752501791981604) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241477) (lf 7969930279830390702118) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835723) (lf 3293529) (lf 112711552835723) (lf 112711552835723)) (node (lf 1089971177462849682) (lf 9371900847131911159852) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12322920488879407054862) (lf 1130533261996294212) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 1135037413527748780)) (node (node (lf 12013707411) (lf 1179664) (lf 12013707411) (lf 12013707411)) (node (lf 8120705081) (lf 9371909876321398472788) (lf 8120705081) (lf 8120705081)) (node (lf 135804250415303) (lf 6789140484234552836104) (lf 135804250415303) (lf 135804250415303)) (lf 69826975031351)) (node (node (lf 10551960982613777399822) (lf 100067101294636) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 1130533258238197772) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 7674593210272011567118) (lf 8389369941) (lf 8389369941)) (lf 2072701))) (node (node (node (lf 9597689991) (lf 3211559) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 9297870667660967264284) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013001) (lf 1071946881670430756) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798663) (lf 9076861041537218084932) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980976582788) (lf 3342691) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 103916265447589) (lf 7896161322331974303790) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008921229187940496) (lf 1130537660177088582) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7986913395)) (node (node (lf 117108525670533) (lf 9297942718657935556624) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548459) (lf 698139315229851656) (lf 1548459) (lf 1548459)) (node (lf 53332287348809) (lf 7305793433487435923464) (lf 53332287348809) (lf 53332287348809)) (lf 140204310323415)) (node (node (lf 15101075601) (lf 136351119769646) (lf 15101075601) (lf 15101075601)) (node (lf 11953940565911115702276) (lf 1130517865209397262) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 794719) (lf 7305649325995941199894) (lf 794719) (lf 794719)) (lf 9408965512754617893054))) (node (node (node (lf 110510650499205) (lf 3375425) (lf 110510650499205) (lf 110510650499205)) (node (lf 34637770711055) (lf 9371900838335818137628) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 1071947981182058534) (lf 44535388872717) (lf 44535388872717)) (lf 13282196222757368004680)) (node (node (lf 6420178585566483398790) (lf 3162487) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508519) (lf 9372080996614564446262) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972369477) (lf 1130534362850115672) (lf 48933972369477) (lf 48933972369477)) (lf 68727329300533)) (node (node (lf 100615985488019) (lf 123154966773776) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575917) (lf 972862740790706184) (lf 4362575917) (lf 4362575917)) (node (lf 136904298930389) (lf 7969633027961332547596) (lf 136904298930389) (lf 136904298930389)) (lf 66528440164409)) (node (node (lf 125356406513796) (lf 123157516910646) (lf 125356406513796) (lf 125356406513796)) (node (lf 5839052807) (lf 1130511268542185492) (lf 5839052807) (lf 5839052807)) (node (lf 1585320401457348696) (lf 7674674287159932289060) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 138555109933248)))) (node (node (node (node (lf 1409359877) (lf 3326217) (lf 1409359877) (lf 1409359877)) (node (lf 7046897703) (lf 138551887888456) (lf 7046897703) (lf 7046897703)) (node (lf 57729259986953) (lf 1130517865746268182) (lf 57729259986953) (lf 57729259986953)) (node (lf 133056612319460) (lf 9076734923155465437220) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 42333143965709) (lf 3457359) (lf 42333143965709) (lf 42333143965709)) (node (lf 368657) (lf 9297969755648862617644) (lf 368657) (lf 368657)) (node (lf 8707854107422429315212) (lf 1130537659237564472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13429720636300764741676)) (node (node (lf 14026940559) (lf 3539327) (lf 14026940559) (lf 14026940559)) (node (lf 9076626847213796245654) (lf 116561923440716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 1130538762775740532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664330421)) (node (node (lf 33537050976269) (lf 100066161770526) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592303) (lf 828747552983023628) (lf 4362592303) (lf 4362592303)) (node (lf 2056415) (lf 7674521152677973508110) (lf 2056415) (lf 2056415)) (lf 136905641107641))) (node (node (node (lf 13221798021) (lf 3391773) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 136353804124246) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 891802890870751259) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 9076861025044543668262) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293082253) (lf 3490139) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987297813) (lf 9297969756748374245422) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448785) (lf 1130538759554515012) (lf 5436448785) (lf 5436448785)) (lf 8523735143)) (node (node (lf 7748434236364146507923) (lf 6715317483540607893520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184565) (lf 9372062998708729348180) (lf 136902151184565) (lf 136902151184565)) (node (lf 118211661586583) (lf 9002749773083725561864) (lf 118211661586583) (lf 118211661586583)) (lf 113039213249465437307715638)) (node (node (lf 12819095695) (lf 116559775957036) (lf 12819095695) (lf 12819095695)) (node (lf 17114325167) (lf 1130538755796418572) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 7674728318260832927758) (lf 8389369885) (lf 8389369885)) (lf 16980549869))) (node (node (node (lf 10134610055) (lf 3326247) (lf 10134610055) (lf 10134610055)) (node (lf 846771849111306380) (lf 100066027552796) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7969930299079227113608) (lf 1130504672680280102) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 8781623065464292442182) (lf 16577798375) (lf 16577798375))) (node (node (lf 3154255887) (lf 3260777) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025301) (lf 7527136372163099492404) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008921229187940496) (lf 1130522267685158992) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16443662515)) (node (node (lf 954848892909928580) (lf 7379562399781945344016) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564843) (lf 738675560167014408) (lf 1564843) (lf 1564843)) (node (lf 66526963769429) (lf 7674737322161552801800) (lf 66526963769429) (lf 66526963769429)) (lf 9372063017957968363734)) (node (node (lf 123158188507280) (lf 105565196386356) (lf 123158188507280) (lf 123158188507280)) (node (lf 125907571875973) (lf 1130531059349127182) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376054815) (lf 7969930271034297679894) (lf 6376054815) (lf 6376054815)) (lf 17114800353))) (node (node (node (lf 109960357789828) (lf 3522881) (lf 109960357789828) (lf 109960357789828)) (node (lf 131403384971407) (lf 9298275991627431346204) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947084) (lf 1130538757541249062) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 136355080093924)) (node (node (lf 783713206245908614) (lf 3309943) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93694038668630720082395158) (lf 9298113881832055013440) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610181) (lf 1130533264412213352) (lf 64327403610181) (lf 64327403610181)) (lf 112434528969722038816768052)) (node (node (lf 118208171532423) (lf 9298275985030361579536) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074909) (lf 1062934733338279944) (lf 4094074909) (lf 4094074909)) (node (lf 1117012018962530504) (lf 7674584201973245181964) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 66527500640313)) (node (node (lf 100617059360903) (lf 139650191573046) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023044231) (lf 1130522263658627092) (lf 127008023044231) (lf 127008023044231)) (node (lf 1843421) (lf 7674728330355460833316) (lf 1843421) (lf 1843421)) (lf 3219847))))) (node (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 126455515504774) (lf 123158187999296) (lf 126455515504774) (lf 126455515504774)) (node (lf 126458200121478) (lf 1071941933398343700) (lf 126458200121478) (lf 126458200121478)) (node (lf 843877) (lf 7969885242734605287460) (lf 843877) (lf 843877))) (node (node (lf 2885804043) (lf 3260741) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664260774) (lf 7379481342685233922078) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871693) (lf 936849887965347896) (lf 130305886871693) (lf 130305886871693)) (lf 7449976939)) (node (node (lf 44531361898509) (lf 3375485) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802102669479) (lf 112163608428616) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 1108013062084804712) (lf 117112149942421) (lf 117112149942421)) (lf 139104664576213)) (node (node (lf 963870386419851410) (lf 100066027552796) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953559221) (lf 1130537656016338952) (lf 12953559221) (lf 12953559221)) (node (lf 761931) (lf 7674728317161321299980) (lf 761931) (lf 761931)) (lf 16712130793))) (node (node (node (lf 4630683653) (lf 3162383) (lf 4630683653) (lf 4630683653)) (node (lf 3825508361) (lf 136353133035596) (lf 3825508361) (lf 3825508361)) (node (lf 48933166948361) (lf 1130533258909286422) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852630117) (lf 9003056033251550101540) (lf 7852630117) (lf 7852630117))) (node (node (lf 81000833945388945089052676) (lf 3342675) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 7822338316140471222316) (lf 3691421747) (lf 3691421747)) (node (lf 6376005647) (lf 936856485035114564) (lf 6376005647) (lf 6376005647)) (lf 139104127590573)) (node (node (lf 936828446616682632) (lf 98965710602256) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524279136309) (lf 136353133035596) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106488855) (lf 8559919828922833928200) (lf 48934106488855) (lf 48934106488855)) (lf 9298262528114529304756)) (node (node (lf 10537312397) (lf 123155906297886) (lf 10537312397) (lf 10537312397)) (node (lf 4228243487) (lf 936833944040112140) (lf 4228243487) (lf 4228243487)) (node (lf 2056395) (lf 7674584203072756809742) (lf 2056395) (lf 2056395)) (lf 9187586568371679461560))) (node (node (node (lf 4764803079) (lf 3408159) (lf 4764803079) (lf 4764803079)) (node (lf 3020251149) (lf 2031736) (lf 3020251149) (lf 3020251149)) (node (lf 119311039013061) (lf 1130517866685792292) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892455) (lf 9076861034940148318264) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 3490145) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593222676) (lf 7822284274044454305838) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750363153) (lf 1044943975603830854) (lf 53331750363153) (lf 53331750363153)) (lf 139654017663206)) (node (node (lf 46732801187861) (lf 9371657637358869921808) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261812) (lf 139654889193596) (lf 136352328261812) (lf 136352328261812)) (node (lf 9076798002144061571222) (lf 8560036922513145774088) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204444672183)) (node (node (lf 15100797085) (lf 139649520484396) (lf 15100797085) (lf 15100797085)) (node (lf 12953559225) (lf 1130494775464869902) (lf 12953559225) (lf 12953559225)) (node (lf 14832803997) (lf 8781623034677966864398) (lf 14832803997) (lf 14832803997)) (lf 2089087))) (node (node (node (lf 13356032135) (lf 3424565) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763625100) (lf 9150485866255372320796) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663051) (lf 936839992360697894) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 9003056057440805912656) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365067) (lf 3309933) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759972) (lf 9298059832039456702516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 1130534362313244752) (lf 14430150867) (lf 14430150867)) (lf 2007157)) (node (node (lf 1237015) (lf 9298059812248247402512) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 1130504670667014152) (lf 2056371) (lf 2056371)) (node (lf 12691900407449987481672) (lf 9002947931467330224136) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 9372058511608756486326)) (node (node (lf 99517413499013) (lf 138550545711156) (lf 99517413499013) (lf 99517413499013)) (node (lf 954875284611965060) (lf 1130537656418992142) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 17114587351) (lf 7305658340891777351716) (lf 17114587351) (lf 17114587351)) (lf 16980385985)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 3825524773) (lf 139650862661696) (lf 3825524773) (lf 3825524773)) (node (lf 57729259987013) (lf 747682760361295894) (lf 57729259987013) (lf 57729259987013)) (node (lf 1594336947366314084) (lf 9002902910864219226148) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 11476787339) (lf 3227975) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 136350046027806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 1044936279022436408) (lf 130306155323533) (lf 130306155323533)) (lf 16040943819)) (node (node (lf 5435957261) (lf 3506557) (lf 5435957261) (lf 5435957261)) (node (lf 135801968418967) (lf 9150539933640156676168) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704738771093) (lf 1099008061853302892) (lf 134704738771093) (lf 134704738771093)) (lf 139104933028053)) (node (node (lf 237595) (lf 116558702215196) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 698139315498287116) (lf 12685058205) (lf 12685058205)) (node (lf 1827037) (lf 9076734909961325903884) (lf 1827037) (lf 1827037)) (lf 136905775456441))) (node (node (node (lf 11074084997) (lf 3195157) (lf 11074084997) (lf 11074084997)) (node (lf 860169) (lf 123159530176596) (lf 860169) (lf 860169)) (node (lf 57729796874249) (lf 1130538756467507222) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 7969822193439333613606) (lf 6778560549) (lf 6778560549))) (node (node (lf 112709673787531) (lf 3178841) (lf 112709673787531) (lf 112709673787531)) (node (lf 12282388627) (lf 9150503889449974857772) (lf 12282388627) (lf 12282388627)) (node (lf 7449665551) (lf 1044942876092203076) (lf 7449665551) (lf 7449665551)) (lf 1135037413930598572)) (node (node (lf 5570207763) (lf 112159850332176) (lf 5570207763) (lf 5570207763)) (node (lf 4362543157) (lf 117661971955796) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151126) (lf 8559928836122088685576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69827109511223)) (node (node (lf 8117414155484147122316) (lf 139648580960286) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 1044920335097200652) (lf 12953575599) (lf 12953575599)) (node (lf 6510321741) (lf 8781388847497343172622) (lf 6510321741) (lf 6510321741)) (lf 2089211))) (node (node (node (lf 2617434119) (lf 3227941) (lf 2617434119) (lf 2617434119)) (node (lf 4094009357) (lf 139654620758136) (lf 4094009357) (lf 4094009357)) (node (lf 119310502109321) (lf 1130531060825522212) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 7969930296323065118788) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046280383705464964) (lf 3195235) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 99517816152213) (lf 109962840309806) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556881) (lf 1071965573368102982) (lf 123709085556881) (lf 123709085556881)) (lf 139654017630382)) (node (node (lf 117108525670547) (lf 9297933711458680799248) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558540946620442) (lf 1130480481410842632) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1777753) (lf 7674674271766769500168) (lf 1777753) (lf 1777753)) (lf 140204310421719)) (node (node (lf 12953297041) (lf 116559910174766) (lf 12953297041) (lf 12953297041)) (node (lf 11953868503918762827780) (lf 891797947900542990) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 9298167940976408625308) (lf 7969930269934786052116) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 14093884496544365527102))) (node (node (node (lf 4899086345) (lf 3391803) (lf 4899086345) (lf 4899086345)) (node (lf 7449468943) (lf 9371864809538799108124) (lf 7449468943) (lf 7449468943)) (node (lf 128656552321162) (lf 1044926383417786406) (lf 128656552321162) (lf 128656552321162)) (node (lf 9076870068535266164902) (lf 9076870070726705397868) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938927759) (lf 3482023) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 9372080995515052818484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 1130531064315183192) (lf 14430134419) (lf 14430134419)) (lf 68727597867093)) (node (node (lf 10256777044238822162438) (lf 9371900831738748370960) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224227824150015983770) (lf 1130512367248523272) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709622509769) (lf 9076861008551869251592) (lf 123709622509769) (lf 123709622509769)) (lf 66528440393785)) (node (node (lf 98967590576260) (lf 112162400469046) (lf 98967590576260) (lf 98967590576260)) (node (lf 1630279) (lf 1130494775867523092) (lf 1630279) (lf 1630279)) (node (lf 53332555800657) (lf 8781397866791225835556) (lf 53332555800657) (lf 53332555800657)) (lf 1144052860462039232)))) (node (node (node (node (lf 80273610948740) (lf 3178761) (lf 80273610948740) (lf 80273610948740)) (node (lf 319497) (lf 123158724870216) (lf 319497) (lf 319497)) (node (lf 44535120453641) (lf 1130511268676403222) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925351) (lf 8707800041680603316260) (lf 1925351) (lf 1925351))) (node (node (lf 24740957888523) (lf 3391821) (lf 24740957888523) (lf 24740957888523)) (node (lf 385041) (lf 7527055302971760164908) (lf 385041) (lf 385041)) (node (lf 8117504253868195217548) (lf 1071957876786708536) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68726792429645)) (node (node (lf 9731956877) (lf 3408255) (lf 9731956877) (lf 9731956877)) (node (lf 7010591510958326464662) (lf 136352864600136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8117540287063797563540) (lf 1099009161364930670) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905641074869)) (node (node (lf 1269907) (lf 138548935098396) (lf 1269907) (lf 1269907)) (node (lf 16980091037) (lf 1130493675819008012) (lf 16980091037) (lf 16980091037)) (node (lf 1810587) (lf 6051198666989325418510) (lf 1810587) (lf 1810587)) (lf 16712114361))) (node (node (node (lf 13221601413) (lf 3277079) (lf 13221601413) (lf 13221601413)) (node (lf 10994736874783114616842) (lf 139652204838996) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 128106595147973) (lf 1130504672546062372) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 8560226090190170095654) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321394720901) (lf 3342681) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 9298276000423524368428) (lf 1482805) (lf 1482805)) (node (lf 12322920488879407022094) (lf 1071964473856475204) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 1957999)) (node (node (lf 14161191059) (lf 136349106503696) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 136353669906516) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441649815) (lf 7674584199774221926408) (lf 119311441649815) (lf 119311441649815)) (lf 113039213253971786519461942)) (node (node (lf 10671546511) (lf 105564659515436) (lf 10671546511) (lf 10671546511)) (node (lf 12819292319) (lf 1071941932861472780) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 8560036925811680657422) (lf 6241820701) (lf 6241820701)) (lf 14020088513050675347548))) (node (node (node (lf 10134560903) (lf 3227943) (lf 10134560903) (lf 10134560903)) (node (lf 103915460010125) (lf 7527046286976412385308) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035209) (lf 1107975678689460260) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798631) (lf 7969930297422576746566) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 116559910174766) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912656949392) (lf 1107994370387132486) (lf 114912656949392) (lf 114912656949392)) (lf 7986896979)) (node (node (lf 117110136348821) (lf 7084360451406527102992) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548443) (lf 1130484879457419272) (lf 1548443) (lf 1548443)) (node (lf 66526963769431) (lf 7674728314962298044424) (lf 66526963769431) (lf 66526963769431)) (lf 140204310323383)) (node (node (lf 105563720745104) (lf 138550143057966) (lf 105563720745104) (lf 105563720745104)) (node (lf 117111747322053) (lf 972862741193359374) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523620447) (lf 7674584207470803320854) (lf 8523620447) (lf 8523620447)) (lf 17114833145))) (node (node (node (lf 79174032212100) (lf 3408193) (lf 79174032212100) (lf 79174032212100)) (node (lf 61026049777679) (lf 9150548916650155622428) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 1130534359494672422) (lf 59928820162573) (lf 59928820162573)) (lf 136904835915977)) (node (node (lf 711647915559436422) (lf 3211639) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424767508503) (lf 109964048269376) (lf 65424767508503) (lf 65424767508503)) (node (lf 46734814781461) (lf 1130537661385048152) (lf 46734814781461) (lf 46734814781461)) (lf 68727329169461)) (node (node (lf 118208171532435) (lf 136349106503696) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575901) (lf 1130522262853320712) (lf 4362575901) (lf 4362575901)) (node (lf 136903762026697) (lf 7674512144379207122956) (lf 136903762026697) (lf 136903762026697)) (lf 66528306077785)) (node (node (lf 1026919682631049348) (lf 1490998) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12027736550504451858438) (lf 891797948303196180) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1585320401457348688) (lf 7969822192339821985828) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162371)))) (node (node (node (node (lf 2483101701) (lf 3178765) (lf 2483101701) (lf 2483101701)) (node (lf 7046750217) (lf 139651399532616) (lf 7046750217) (lf 7046750217)) (node (lf 48933703852101) (lf 1130522263792844822) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876069) (lf 8560262117887677497380) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 3178833) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362444817) (lf 9371765739143089799212) (lf 4362444817) (lf 4362444817)) (node (lf 8707854109071898083468) (lf 1107986673805738040) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104127639757)) (node (node (lf 9731940489) (lf 85771570872336) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 9150539935839179931724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834291348) (lf 5239505895649074839560) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 134705544077493)) (node (node (lf 51129237020685) (lf 105563719991326) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362592287) (lf 882790748511567884) (lf 4362592287) (lf 4362592287)) (node (lf 1826971) (lf 6125057700878335901710) (lf 1826971) (lf 1826971)) (lf 16712016089))) (node (node (node (lf 1105927) (lf 3440925) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 138552827412566) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 891802896575283236) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 7969930289725995352120) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479126669) (lf 3318163) (lf 112710479126669) (lf 112710479126669)) (node (lf 93089501971846011145191444) (lf 7896026214343152943150) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223433) (lf 936857584546742342) (lf 6510223433) (lf 6510223433)) (lf 8523735087)) (node (node (lf 1220629) (lf 7084252365015470014480) (lf 1220629) (lf 1220629)) (node (lf 105565532897460) (lf 9372081013107238862932) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804653068487) (lf 6789149491433807593480) (lf 135804653068487) (lf 135804653068487)) (lf 140204444672243)) (node (node (lf 14966579343) (lf 117659287601196) (lf 14966579343) (lf 14966579343)) (node (lf 17114325151) (lf 698140415144149006) (lf 17114325151) (lf 17114325151)) (node (lf 15101305045) (lf 7969885230639977381902) (lf 15101305045) (lf 15101305045)) (lf 16980484317))) (node (node (node (lf 11208351879) (lf 3457321) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674276) (lf 9297978754052024352796) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560226109437932765320) (lf 882796796832153638) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 9076861042636729712710) (lf 15638257863) (lf 15638257863))) (node (node (lf 2080497675) (lf 3309929) (lf 2080497675) (lf 2080497675)) (node (lf 103915996881045) (lf 9371810779537410097204) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 1044949473161969744) (lf 1728595) (lf 1728595)) (lf 16577880275)) (node (node (lf 954862087519248530) (lf 7822284257551779889168) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564827) (lf 1130493675550572552) (lf 1564827) (lf 1564827)) (node (lf 66526426865737) (lf 7969885227341442498568) (lf 66526426865737) (lf 66526426865737)) (lf 9372063017957968363702)) (node (node (lf 123158188490896) (lf 109963242962996) (lf 123158188490896) (lf 123158188490896)) (node (lf 125908377247941) (lf 1062934733740933134) (lf 125908377247941) (lf 125908377247941)) (node (lf 1040479) (lf 8560262110191096102934) (lf 1040479) (lf 1040479)) (lf 17114800321))) (node (node (node (lf 109960827576454) (lf 3547567) (lf 109960827576454) (lf 109960827576454)) (node (lf 105015105872015) (lf 9372080982320913285148) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323595) (lf 882806692436803640) (lf 130306155323595) (lf 130306155323595)) (lf 128108541542600)) (node (node (lf 783713206178758790) (lf 3424633) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855654) (lf 138551351017536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 1071984265065775208) (lf 48933972254741) (lf 48933972254741)) (lf 112434676557187076642734132)) (node (node (lf 118209782210711) (lf 9372080975723843518480) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 1130533257969762312) (lf 8389107765) (lf 8389107765)) (node (lf 1117015867454570696) (lf 7969732107153134878732) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 13872496543863466033208)) (node (node (lf 127005875364007) (lf 109964048269376) (lf 127005875364007) (lf 127005875364007)) (node (lf 126458200129735) (lf 1044920335634071572) (lf 126458200129735) (lf 126458200129735)) (node (lf 15101272273) (lf 7969876235535350530084) (lf 15101272273) (lf 15101272273)) (lf 3227907))))))
set_option maxRecDepth 524288 in
private def p33640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ef4390476580420f4c7e084ff0eca386c16e8dcc9fdb1e1c70e4f279e4e386a7f5c24106dd3d9e6fe843708051cee7b388828e6f1cec30587369fd300847e0476580420f4c7e084f31c3618cc3b24fe78cbe11042014fdd80763f727f2c6611e593f8e279850d07a637f2360c6870d813f7e00c8021003a3f7a7f0c65b0d953f7e6e68dfd0a1a18d47eec44d07d53f6e0d380331e953f6632a852507ed3f5e36a87389fab069c7e9c00b00263f46286815c9f9f3b244464fcd90e622527e5c00b0026143c16e81609f9322fc42d45338b361252298c5330a6216aa7e3cf5711ad3f161848e1c9f871abc30d87209f8318b427e83d29eb706a435a454b88723d6a2a4c5490b32152a775c0671dd53efe27385469f7b13fc1e94fb580a2103c2968fb11f6a05ba7ddc63f0a163d727dcc0331f6f069c7bd4fb59f3a22427d9c52714293ec632a852d07ed3ebe02b807c863f19a402d8404863b0c741ad831e9f5b18cc3cc86809f57139c28d4fa98c661e6c3404fa78092020c0044fa591f220aa7d1c00f0016060a7d0c00b03093e7e36c87850ec53e76476883686a7116404042ef80c2100a175c2ef06a60baa763c0671d8d3e6e2f485469f33112454ec6350cf5062e1bc837306ea2a720c3c18b0026061a35ac13302b51ace35a86130d653e5e32181f68a0f141c2d54f938112032a733c3b5062d390e7218f931cce39827cac13303093e4e7218e409ccf1dec7334e439c86398c3bc8e3e9c871df43bb8e429f23055c1744f8f811203d27c6c089019d3e2e3d787ad0fdd1d9636c87248ec31d8430c87649f1319ac1054f87875e3b727c2c0f904760224132486b920221aa7c1c7310e5a27f27c0c6630fa21d7a7bfc75f0eba0c542a24f7d861215127bdc08901993de627486e49eef2234478c90511e13dd604480f69ee708ec00b4f7180a60fda7b7c2a906dd3db601d815c9ed7199c30e4f698cce01641034f67920a20627b2c72d16253d8e4458903102d3c860098f209ec310bc20a8b6e9ebf08e41424f5d889e3d6e01883ea8dbf18743d886df0b55242632d867c8f6f16f43db880b9212202c7acc8c30be91ede2de87b691ff0ddc1e1480d901a23fa7abc90311153d562cb85a9092d3d4e02b80788db71ec436d4f518c4a10841e84f4f8d963d3611c836e8db71b6c2d5408f8472023c07a4f4b8266057206ac3bb01f90346068800d01a93d262e183d7092d3d1e0c883a701c606d27a2c7190e0e18727a1c7ab0e5a1f2a7a0c3830d321eea456c8c7119221ea424c7ad0b8a1c3c3e2452f8a5e22b44244f3f831e17d428081a282bf057c0078164800f001c0018475014d3cf6017864105b607d2040c081001601fa79dc03b07cd1ff600487fd0ff53ce6347846e9db3019476c4f378bee1f3c79ac913118100060008eb29db3150476c4f33877a1f52798c63507c93cbe31b867e9e5b0c141044f2b8a1e15ea794c66104113c9e319867c9e4b06dc791c1851e43005407b4f1f85620dba78ec5c309353c6e38b87a69e3310f478bc65f08093c561548318916700ec0b04803900622cc2b24f13826606223eac7af0fa93c4601e80169e1f139c2d54eb1886e3bfa479c23904b9001600280011d6123ae48188ea900f201c4794be397ca2f8c2d54f0d8c8600f41f44f0b917e2222784c665080d3c1e0db8183002a03d2758c14b1d621592782c1b701f53c0e29b843b08013c0621e8eff8cbe100a77ec4ff14253bee09a836e9df300e417181609d0f06dc7434ef78332024a759c5651d660f4a75ec8ed1165211675e88449deb1994779c66d050d3b8677088449de31adc1454815902a21123dbc7a90f6d3a1e07b801503052276743889c9ddf1a243634eed8f5e082c333866b0fa93bae33684029dd319ac1044ee78272060a772c13303053b8e4cf81c713113b8648a88c09dbf05540a780169dbb08e41454edb8b86145a76cc669080d3b5e2d889969dab07340e989809da719b42034ed18cda082a767c5c10996125a766c4e70a393b2e442882391f2208a44dc915113520c6476883091cb23e44724eb19d6220ba764c90511053b1e33682089d8b0f4447288f911093b0e41e88c2901f203c44e4815902a3b0646085f69d7f3a0c4614ebd922a241a456c80d11593aee4d78a0f038a266275cc5c909393ade1c48e969d6b1594759c8831d6324144584eaf90ce240441f4ead9106241446c4eab832a066407b4ea98de20dfc3dc4ea78d121aba342c239050d1a0e34186110d093a9630c861b0d8d3a8e30886130d8d3a86408890e9d3f02543498e969d3b05641f0851e9d37244c4834e9386fa3a4a74cc32106c60a3a74bc23904c53a563d683950d561f12429c7a910a53a4e3d485bd0de21ee2748c87d07853a3e43b883d921620f2432c90b10c913862a984e10a093a3609f86e70a313a2e1548e8984720e341b748cd831e16f40d1487d9d0621da429c5bd0f711b3e31f83ea8d9b240c42940fd8d9a185c36740fb81f6004407e4813902621f23fcc7f9119a183a743c8ef12313a1627385189d07242c4844e8190ea39fe48a88449cfb246c425c8c91095244e48a89129cf702541314e79871a097a73bc60f11ae240c46648419226245443a48119022210273ac5d50bed17ee0c785b306ee068a2fcc46b0929160e2fd85830bf139ce34883690b55) (ReplayFast.packedGroup 6 0x3854702883900ee01fc7f2818280ff01b469b8e15012620e4080807f08a237f41a987a1026120e670281011bea20e46eb807f00ee1164228802d1c2637f46e688fd030737a432c805302020034007802b1afa04146d381b701ea060c791826905e23f2444948398202014403f807710721164228802d1c2637f46e68527116a1da441b48fd8cc2082417883151c3a195429288b78eea217a41cc2f105e620e245ac83702e2187c75a409380da34dc70a809310d3197c2228402858b1d3418e409380da34dc70a80930f420b1241ccf291bd10b1670282c5107219dc22c84511c2637f44348f268a3f00b403b451b8a36164428f48698ed2082417883151c3a1954292885f1b9a00b403b82070622405c08c8d7d1b4e00940268fd9111a224c4458905117e240c44188fd115e1cdc39c85650f8e182427984af1ffa38647778e1690bf13fc0138565116222d448288bf110623f41e986090e7120e61628df50f3e401c7098e050cc2082403e8315006200b470e8dfd1b9a149427f8a13142a139c28b858f0a850b166fa90071c0a375c16284591c26149c33b8209029228ea41bc12b09fe20ae0b78565107221cc45b42c59bae37d470282c51bd20bcc4f6831d0f1a1d347d98e12858b375c7028661041201f401682330f32384c0a48fb2846737346fa8e1b05d60aec4ef41498e9a1522049ce1500da34dc0498e050d0611642288e131bfa08cc0988077001e00b46e684ff126205244998fab09ce18cc28b858f2046150a0a4c5210a4a3f140c441319c2601b469b8e051bae014429381310cb20fdc446890511061fec4178077003200b40158dcd1afa04ac27f8009029202641e742339c2a01b469b8e0501261a0c2288dfd08b2384c08f8d7d004a08cc7f28de90cb2014c08c8da7010609ac7d383450392060c0c381290a4200241fb8fcd101108ce70a806d1a6e3814049868308a237f408f8d7d004a11647098dd700a2149c098865907ee224c44788bf11f2216c415865900a204646d38855010609ac072816903f504c67028e131bae149c0288e1500da0c8c6f4866104120bc41838e1d0a923ec451e889104661db4476885f1c3620dc477816f10d204c409582c51b9a0b744f04fa78cb20bc418481fb1c3a21747e68fd890ab1964029808304d63e9c40488050ff621cc45f8905112a216c41483f703f605ac072457d8cb2014c42a885d120a21cc441889507ee14842be8fe30a1a00946fe4eb58eea408c70e40939bea405c75a8dd70d06024c8034fc99f9207ea812c67d0c261b2a811c65d0cf9024e22c8e131c0a31143308209040e0c5470e87750a4a24dc03a8a3d02f2005c074823f012640862d0859b0a85401e10a8de89d6b3ad4793cde9042a37d275ad0170d06381480384591c26149c3308df51c2635f46fe80251e4e19f43198e1b09fa3ad47e04f278ef63c9a80fc479203b09444dd50178056047c03b50138056047c03c50078cc22a762288a9c82e3009c27f812b07a605bc440808b920620ca036ce15011605c40369007203a1e6c70d86270c5a385c6fe9013202d40760b8865f00da187c33e5011806e404247ac89311ea1ce2806c50d0a1e40346fe501b86120d120b8ce05008e04041158217021204346fa8de91b4e35f43308f2d0412375c18381711c39406616b82cb06dd159e44184ff120a22c42b3406d80da405e0868d7c8d3b1a1c34e406d80da400a80ac67d200b1a0c31a845c9ecf04ac0b7406d8cc208241788207076a01b40808c47188a08ac15081091bea369c79683070602022413c8dd71c3a0dbc1e381711c0a40547098f670a522204481883302de04a40959005002d405622089fe82e3198410482f1202a14b444888ed106e05c40d88f749f6f06dc07b4f678cbe384c7db8f669e470fdc2908f22a02b3ec46eb81b71ee9404e3188037086e404624983e88a7714ec2d55005806637327dbc021021a35f41e883d308e213fc6e68033020204247db8da68117385404590052006187c807c6610cf940363168e1a8e7f1b1c39f861c8627011c7ec430d861a0c4c1b7408b81163852800c4370cfd022e802808a9fff19547ff4ffb8a42101a045c08b035a198480148cf920a233c3074fe78caa3ec429688930e7a23d645f88fc835b18c433e408b835a022c7fd4807900e22223b2c90311e9022e80081ad0eca387432f8e170412081c17883b50f3e384c1158df51e5a0c046eb852901163d9a3b2c65f0f1e37d410d8de904121d3420341ada00640047f381ad1c3a058c6fe8e130cbe385c104820704560bc41da8df51e5a0c046eb8529011506b60b18dfd0042384c0d68de9008a086c6fa90090ec9402e40c8070835b197c805820882c7197c21b8a9c8117010c6238c45004201c440c8817120a240c44188331f820f441e9816f1c3611e427984ff025235f46e6803305ba005c0b1808b035a0dba805c307200d402639d8070a00f08ac6fa4fe79fce40027fdcde904363fea802c22b1ff54006702822b1bea4004801c2171bd13ffe02385271ffe0fda800c0470cc23cb41048dd705e20c1c70e8fb10a5a3ffe4458891120623b440b883700e2000c0b74ffd988e31141e8847108f235f401981a702ca0574745801501a53fee3d08df49ff31a2470c4ff78d121ac27fac30704113fce01083d29fe31a243654fef8db2)) (q (ReplayFast.packedGroup 6 0x20ae69b88b500b2375c03680e9002e04a433a882b02dd22f621c8402911716341a7888b11790c7e212900282e30b3418f8d3700b601b442d807d1b9a00c46fe8625084a05c218fc31f1a6d3ed602d807c9ed31ff446c431f8a4214a418f8e1c9d17009c8014e1b8cca100a70bc63b202137d61da8e8a91172324438428180b23da4333827b050240da166cd3700da385c1668e130efa1dc46fa8e1d116a217602c8fcc859b0b3445a431590e62172166cd371116385c3b4802d1c0a01b402c82cd1bae40546fa8fcd10b63874227876b1bfa386c28782dd0686058417881291f690b3670b806d059a37d43b98e1d0cd614e418a8fee9c2f22bc69b8de900b201b470290311c26106432690271f9a38747ec8893117e237c33a806d0c46385a81dc02d205540e645f88df0ce940de104830106dd40c68188a46a0670a644ea50318f46409a7ffc0771e4f003407c4e198cc63ffa445c88b116b37a4457c21900d9222e8138dcd00da381469b80591f9a387445a8e13083214943b88fd91116240c45785650a02385e70d8797148d22d669b80591c0a01b445a8409081e385a45acd37204e01647e68e1d1b9a01b470290310ed21dac70d8fbb1bfa0b346eb812b116a3ed2166c06d1a6e01647e68e1d0ed6386c3b48e05188e3114182820304120d0c1a28667070e0b341d78e1906de09e479350319a6e01647e68e1d00da19348188dd720663ec2818cd3700b201b43268305040608243338e19206214841fb9033912622fc46f90331c3640d63118674a06734dc036864d1f7637f43128674a06334dc0c38189001e01dc0778f26a05f179c799502d806240ae02c807c87e30fc44f05029862a3ba2792c05702323c92813cdf5202b08b4036500d8ffa2232415c08b11ad0b5e16b81a902ca056c27981291055401e335820482cb0b5c0d481649153230c48588a8a00718947de46db8db614462d5813b09e1141e28885069fff1f443ae4ffd80c60c547c44fef80da1da43bc87630db2386a7d5c6391fdd34de7d58d369ff3069c0ad4ff58a4e0fda7f6c66508093f8e1838ec69fbf0c147634fdd80c2101a7e6c66b1fe93eae117806c9c2b1a243e886c68f1b1a2c2d5453f80ce3b4a036ce150f1a197c03684090a7e3f1469b453f842e3eaa29dc53f0a753f2e42e860f10e623527d6c65f1f593eae70a878d0cbe01b42048fab1bd13f262e185189f8b016c2014fb388d618727d6c40908053eae03384029e6f175c79b4fa78ab628ca791c6510d0e21b639c88cf11ed1e3670a8e051e4600fc43687690f1a34dc02b805900aa375c6f48da70cb23e9c6fa87a50f1e1e6c7098e1d1c36149c17d86d50e7223ec476885904d607ea7d3cf230f1a3e9c69b478d90da3c8c0058e0500da102470a841b0822384c6fe87a50f1a1e6431a857d07d637d470e8e1b1b9a0bac2b682bb043627846f4852d00c6375a7d3c059200d3c9e2578da691c724144714f239c0a3c8c0368e13081a37f4204841b11ea34da791c86d0f3e385275ac62d0a061bf270bcdfd11eb00c403e48279206209a441c2510c5211e434e486d80da10243418e1490b700b403e457d8c6a15f242ac1b7030920be0068fb68afb14347ee4131922a21b41a7407f881201f2036c06d00fe016c69b8067200501fe036803f1c2a381403f813100ae01646eb8de90afa19643b487a50f1e1e6c7098e1d1c36149c7ec86d505f623d22bec0591bd201546d3826b007e015c6eb8659001600442be8e130a4e0fdc4468893120a22fc441882f10b607ec17882fb0686387415b865d153a37f442a8dcd05ba386c7e084fd0c5a00941e68d7d08e2069c08f80cc90ab04ac27f8027029515f602c8de900aa369c135803f00ae375c32c845906a6040408f8d7d103a37347e58e1b10aa15f447ec1fb116b0bc41e4834490ab187c316900d1eba37f240ec12b00462152119c5010ac904c670a806d1a6e04c4801416d8db21d72098cd3700fe1e840318dd702da384c02f8da700fe1984702803f0212149c6238c45026237341198343068a081416582d7075e0dbc13d84af1c3108ce17883071ffe38720b6c07f0f4a3f7c02f8da700c6375c3308e05007e04246238c4500e2207443988951f6212bc70e8e19060e0d0c1a28205070e0ebc13d836f05960ab46e687630a4204c600e812b02da01c203fc07f00b23c9a03fcdf51a6e08cc6fa8d371c0a04c4031805f1bae369c45a81091c0a384c69b807f1fd922d67028d3702621fee3309014826337d409880630467086c6f441319bea00fc6eb821b1bd204c43b4878d0f32387470d86550a5a0bdc7d886d511e904c602f8da71bae00fc0058013026204247ef8071103224144418821095e3864119815d0336069c6be8083014a029c12284710ff611346fe84791c2e20ce3188ff68ff724b40e88580846740347f1413180be369c7ef803f0262042403841319b9a04ac02f8da70cc237d401f8819103a24144398883105e22547d88e1d046611346fe816d0a4204c427983d302960aec30f86291c36385c36c84af1ff218720b6c817120620cc40c89050ff605b406f8008846719847d682329073186c36541319b9a04c470d81838c5a140c1e941318c661b6439287210ec60aa41c882e480ff0bdc7ff406d9c2a01b469b886900fd024e016807880ff024c080806d1a6e) (ReplayFast.packedGroup 6 0x37fe70384391bfd0fc61f8879b1b613f0e27f83ce9f6b18cc32e87830cf93eae1dc836e9f4b17b40ec4f7980ae01da754c6210ce93a7602b8f949d2b0b7428a4e878b1a20ea2b3c567117139ce29389329c4b113c6fd4e138aae24ca6f7c1a702bd2bde17b852913e5240e36c87811c31240625484070cca37ba445c4a9080e1994712483182a204f2367c0251d0d0fc63b4878f1b660bec7eb4007800e28620cec7a10d05001e3678007000220c40ce87a50d0506763678001000e20c4709819d0afa365c7dd8db11b4a368417582bb07e120c67548f791d391b3e00388010d9e0164202800111ea39ca0a5c83102952166018863507d11b3e3678801000d1b3e74c8001094a3c0a32bc6e105d9001e0008657000e3a546d48e130826369232bd02d1205001e00089030062001c57b8e991202222c25286351efe01247038de704d6195c7088e0105f607ec42c8f9d114e3d9c7068dcb0cb61b3c3408e0f0ed23f5a7bfc65d0f1e1a0232bc6470cae1a043c78e1095ef000457b89031ef300c47da4e238f3e1a0a6edc52d1c4537666ec85251bb53da6155813c9eb7016403d4de592b605ac4b8490b921637e410c8de4960b140c5824f478c0e0f427a1c0250c9a3a1c7a0cfcf07ed3cfe28b8f2f8b42125a700c5270a523842481c90300b63c5c7008dff0842387a783c0830ff93b8e46b86749c1b12a42528e0c8d9f144c3674e9980b61002709c05b1e2d2bde57b8275082608546f54df38bd6070257bcdf3082637da445cdd90826375242bc46d1ded061661f8c430b5500267ce800880970ed474c40078002015c7d7800f003200c40158007111606140c482f10102012c0e484a51ae2368c23a88571112367c32c89150cb608546d08fa91b6218b41e888810d9a07ec14a8af690af311c6d98e13100236a2025c08102023ebc0078057030a06c40c4888b000e3c5c016802b006200640008da51af637ec6e5808308ea072c025866110ae0f3c44288230152094470586310cfd215e27984ff0af2381a025cda51af6020c1788de704ea012c135830901ca38447d2865710ad222e02b80071e2e3ebc01880011002240a13acde7042a37ca138c7990a3906766d2840b1b45001e7d7800f00ae00047718185031202040038305033a36ac0cfc22d1b4106762528dec800f04040d8802d005600c400c8001000e36ac096c2191b3d001e25284a1094e382461e8c411af637ec6e58de701063a1c0258881110a1fdc4138823025e04b400380e5033e06741388275111537b66f68df29e07382410c8de690af215c0fd4ee380ae1002739ce731c1210846fd4e018856107c7004ed58aae2852768ce7f03653aa66d584151b493a766d584211b453a566d4842b1b553a2e0ea857e9003180c3cf857e848f091c15c88009d0f11d47a84e73882a102c7004e1d8c760fa2709c52514293816372861c9bfb196c341867f0fba3a8a6f6c22d1c1102ae05580169b5f3a9470c4915894a128c6d749019202381c20a8e1e921708b410a8dec920b199c10349039206381c2058dfe9207107c2098dfa906320c400449018856104c70444058cda101247dc5b31e7d23e63358f7e905f018c41748ef80aa100a40ec105103923b60288fe691ab017478348d380ba3a1a468c7b31ce51ea63d48f409193176c7a148c79daa3b8a45fc5c31d39068e0c781a2836b06440da41a5831e06920d0c18f034106ce0c881b28f9b1eac3e647cb8f561f2a45dc7a91d511ee63d487b88f771ea43dd47cf8f561f3a45cc4251d1521fe3c08faa908721fc421482d90fe20b2439c8c9118d2026439880890c721cc4314861917e2182402c8bf1009224e45f8892904b22fc412489991de2262433c90110cd21be485886e9003242c40048979216225a2c6c9150b19229e47688fa846f23e411b48a391f2228a410c90510411fde48187f68c1f235430748a591a6183a438c8d10c1d163645c858c90df22ec2c644e5914e1392430c8a509c90d3e438834e900321bc1a7423790c208da004c80100111ffe3ff80088fef1fdc0044805900a0022404c809001137a63de86391f85375e02b90168627106c1894dcd8f623de26d3c5e11e8d35f60328f029a6f1984797413d832e04f2372c7b10dc906be0c981ae8d231ecc34841c1832a07023e2c7ad0f89214e1c28852988f018c8144c4580c63f9245ac0671da122be2e48e94911301340298d9e85af122c1f442cd86c60d7418c400185ae3814166804d1b4e34dc08c800090bf0d0c1c38344905f061c077820280030b5c70282cd1a6e000402b804d1b4e20bc03b42e185c23d6a073c0e7002d20ae3f9870f0fe10b5e4578de900023f7c81342678c4a09867458171a0722222000c001204d04a6130835504cd01b63a687a6800334dc45a80590002384c094806d059904a669b80011c2622d402c8dd700a23814036c66d0886100a000c06d1bae04a40248da7116a34dc02c80511c0a19b41038c47188a3b1c180830304f20dbc178885d1c3a14a43b88403081210e40b88dfd1b9a1894000802d09e605920b8c06d0ee2192c69b84090872217c6fe4129916a34dc02c82cd0cda081c763830306020bc442e8e1d1bae14a403687710c9631146238171081210e46fe8625106e373401680771056369c80b82d71afa0dbc0418025047e005c33a81291ed1))) (q (q (ReplayFast.packedGroup 6 0x372224ccfaf005e2284714431f88e2134a180c301042a38f2181c64103e90c0618082211c510c0668a8d1311ba08b4736425785520ed418d402989ea39b4434849912d210e472a8e6b005238a40178d1504ae344c1808e3d1d8e016c33682071bea07cc3208e7109fa13d4736877705b20ce428d8a3284af13d473683011c7a095c434430189ea1f0a12bc49900b600a4714802f03ea184420389690872395473586411ce213f418f843f03de23f47348d151a263f7c763820706020c0c11c836f04ae365423a8b1d09ce14545e1c58f0a8d2bfe308840292d3126402d80291c522456017807c920b18440f94901871a3a5a27ac4f5093123f606082e080ff00bc03f48f7894a397a46ec02f00b220da44fc65b0cfd18be31b81f289330c7c46e8e5f111e046418f4029863e047c47b81e11cd63654094824b093200a4228889e893339a424c89b880533954014862f063e04047358119024a047c6e48e691b2a107c125847501063b2a47bc125063d23760928e68863f0c7c4508e29005e3de2450c225041a08847368e3d188a391a44fc2251cd921a61168e46863f21a472f805b063e3654445c02b00ed21a64348e6b0102222c736889f043238f244fc4091bc6149c6e48049111639b432683f7111a3b2402c888f1cd2112c72a88b90a3e374a447c4a51b91222e6e48457094a39a2434c31f1b2a00ac42fc05500ed1f0e10c8e6c863f0c7c04047c1805e04a218fc7c31b92015404a8de31cd60c7c42f87c11cbd217e7358de30f86372402a831f08120fbc02885270a9221a4736864d10be3f1c1fb4869812a114422b8e551cd20b8423a896890bf08b41128e471c523cf473885538eee40d218fc409021e39a421f855308ae147c72f8e551cda374c0288527004a19347a0831e906f198431b88038412081c0fa8df503e51f0e04081051bc639ac3e18e5f0a9239ca3ffc64303e91f0e04a87c1887210fc72a8e6905c21ede23a892e8e6f13fc49846b586ba098a32bc8230ffd154e018844b00f513ee32181f289eb016c43444a7833e149c250c8031121127e0958083004640340cf44998856104c7368e5f00b63bfa1e3c02f00ed0d0e08a807685c312642c9849e84eb1f446d7420b804e3f0a0d4c2830cce082a096c283120900266ec85271bb5001e0038101001204b402c800100ee00ac0878d70833f01447fa400780120d0c6d2819f1b36001c6d485271475001e0008007025a00241a18da5033e366c0288059081211642278dab1b4606a46d0885d1b6614b47a1888a835300240038459045a36aa0cfc009068636945e18bc1025a016400384090002311c80b8db31ae2195413a8da90a4a067c3308451188a081c1048da31b420bc41da830b004a1dd44998075050236c445b8d9703520b8442f42818daa3f0439c88a7110d067e004812d068636940008059033d09d602c8459033f36ac48a866704120c140cf424f8cce3fc2004c0010216000425280088353016401681330516029e11f8016801304b40048059202e198410482f1040e001c22884450ce210240008275187a31046fd8d7b010611d401284a1094e195c13d8fe71c161a247a886c70ed21f1c3a38e11035237540248e01106e1cdc47b8ec910420f3c05480a709f613d41278e87034506a63188059202e35ec6218c3f0cc2081c10483b506160dbc14081a9005a1ad43e08df50d5d0a0601284751b9613fc1e7888510461f0405482450d5d002600084a50011059615482e4820f19ac1034009825a01640038409000200242a784431bfe09d461f8c430c4a223c42e90171c2235ec325810701061b3c0128475110a3b2441188a311b2029c0548fe7099219d470584a70cae1dac14d82811c1e1edc1e387c315fd00260968059000e1024000888f10ba405c2a98075068630fc6218e091c0e116c7088d7b0c961dc404186570cce0a0410482f1060a37540248e010012372c0b285131c1e188c36a88958cea1ce445388dc8013008c09580091ecd154e0968059000e154c03b488f825a016400086570cce101c6f648898562373242fc27b06dd1d8e120861c8caf3b4c706455380623b4c22d43f18a260fb21a1c12d00b23b4a184ce011ba909d613a8e0908b2381a13ac443088a387a096c00704ea367c1a1827500020c240878d711bae366c6cf80071bce369432c88890812149c1fb8891112a229c18a812d1b5608546d083f1052e23f2096c27502590c2613a8d9f000e0c241a1cda908b22402184c2751b3e00040038de71b4a19644448409043236ac2288da3122a3fbc18487691ea236b423986290992228444f8ec91eae0f342a983f68613102410c8dab08a2368c48a8fef0cb6196410a8da106120fdc447889111463af4264856308e613f46d68db10f363d42184c5270a4a366c6d980570f1e0c2442f83430ec63e7c78986569fdf08546d087a11e07291c2ab8a3a9bcf1114480c2191b55222e80b8d7084eb0004252800104ea379c02d890084eb001c20480011116042c781845908a2381c6fd82750ed238347a88e0b08e618a47f38d7b023e384c26488a11d920f342a989329fcf18a4041802504a23b2e0548ecb07a109d6000800711163c0c13a87a1148d3f963d08f509117111402d821911153f5e2f681da9f9f3a8c4844f518cb606b2712c4731ea137fe6ff84431c49) (ReplayFast.packedGroup 6 0x412a84fc477137542765ae907f045e081c3308c4ca12f2a5c848907f04460894103866116f1424e08e80f4952f424454b8b95044a08345d79095173141de0cc819520ed2a5e2cb85a920ea00c424e835706d2098c848909720e600c484e8c3908f22a5c1369093186142760188225041a26ec23c8caf212a317a84bcc55044a083484b4be381fe2f8a84dc49d196e426623c89baa1230d5c1b482630b52065c2cb81991e2212748488cb7203e2eda84bcc7519fe42563308206a123165c2d48199032e3c4424e9075005e0d5c1b4826321222d3410b8b99040e19841178baea12306640ca8251212211e454b909301fe422a849ca970b3e0d7c103866b0faa1afc559509196d2085c62f82070cc2423e1178caea11b14d418d5073a11a41cc5d9508d84960944628508ba11609bc1358c74a11716a42cf85970b4a2f141368be2a11306640ca80fea10f0e7c1e15085a10a11dc2398b9ea10b2e9c23c8ca6a10704647555081a0fa114483fd07f041a088c5b0507f9862085c5ae507da0fa089410c8c30a0fb31341068c6ea0f7046c7555079823a3aaa83bc11b01e941d60cb8199002d41ce1268b94a0e300bc00b44a18a4a12847ec48038cda019c401506f85b607c2836c0a3034941ae31d86390a2921e62f4874d02fe151a17ec39b05fa0f0c435c86b10f141a63d9868f0b55419e0bb817d002d41962eb87ab031e16cc43750638a9215342738580a0c308fc145447d8b5e11f282fc7090e36187282ec5d71c3a3cd42fa47258c321844392505b88ca117432f8406a0b316cc8234e1d874a387282bc5b3208e415676185f4a0a713042ea90518b66411c827cec30bed20b641688ca818b03140d7504d8b42166c2a3504b836a412677085f4a08f0e0404d81a4a08b136c1704e599ca235942088e58851b36b42d54289851a0d741444b118de21bcc58850438b6222ea820c4ef027940fe02f8202a07b0eac2f187cea07318f40f94f2d827e3cb281bc2dd0e4540d63708dc89de3035c77850318c8218f43e24e1d8bae38723d4c5b90f5111f6234847ca05b1a4c3e2502983fa399a7cfc5db1f3d409e1d087cca02b0dfc37b87b8815b02e40568016a0230aa4174500d8b36126a801c497200318ec1f54ffb8bc638a27fac5a109353fbe234847a9f87199c1024fb792261f3a455c84311553e7e39687cc9ec709747a1c63d03e93d061c285bd0d261eea79cc4e70a89296e45d8a5a9e5b1b9c1744f1988d212d2765c05f002d3ace48788730be13a6e06082629d0f155c2c14e7387561f3473e81b49ce31afc3e74e6f922e39b674188ba9cd71f3c44e84b49cd30d8c12f46ef8b6a1bbc3dc4e5f8dde214a72ace9b0f71391e1d7828a9c7b1cd43e64e29874a387639787cc9c2303bc145490d88de16aa44cc90d113211f2707c25d047a1ab2706c03b1c39382e31c87230c361ab2700c03903dd37fe0b38729063537f631b81f09bf713fc0138eb29bdb249407189209bcf18dc6f1c02f03e5376631a90009ba71e7c7cc4dc9826a0ad20d4c05f0351215602e8854826f04dc0ad4da58c6635be32d87930cf923766fe84da8417018470d40298c86111c16b401f803e082c014812d80be04b241cc6191071223e01a81f29037190c6d2401f803e00a671e8029042e35ba00fc0291ade3724020820b021223747368ded1c8e007c6228de71bc639c44478dd3044638a431b8d37121210243b487a500e239ac40c881b0a023b2475e85651f82149c6ec488f91ba39b46f68e47005235bc4478d95807236526f6c029045635ba6f3c6330f3624226edc6dd0569376672a84371cbd200e321803d100537560318f2c9b9700e432082e303e936ce25d8a4287cf00dc1f34db18c8600f41f64dad811a3ce26d5c43b080536a630d86130e49369601e83ea9b4701746cf4da18c6a112416bc03705ad367e08e8fb691ef18d447b4d9b834e045c7c94d979ff605ba00fc0291ade006400f801d1c52374c6cac6371af70b640fa4d718c661e4c33d49698cbe25a268ac46b0d21310e32f867e98830aa418d486980ba3dd2340c65f086e3ea2105ce6f005235bc43488dd1cda1a041058d95006a223a340c409005235bc10b822b044638f47238e290cc200f431b86811caa1e942138e6a841723747368019001600a46b782170456088c0868e3d1c8e38a43308c45007a00e431b82091bc639546e982f1008604ac0388819102e3b24045816f0a42082c7348f191cbe149c73587a508a61a02105c4a30416397a61ec7a508a61a0a4b4c43d05dd23f632f87a508821a02105cf011dfe39a42208475041639aa47bc43707d12376014822f1add2286336820690d300a46b78869111f088c7144869805235bc43482171c7921a673780291ade3454689822f1cda20dc033805f1cbe12bc6e443019ec601c2014c02910d20c0422c8e6d043238f402c901690d30c0408f8080860300a41808e690f87115424cc12501010c0601483010062113c03e805b00aa223c72f43019b2a043c1808de31caa009423a849909ea372404180490f86016c47b47c38602378c6ca885b00fa374c017812b1c52092c3fb881f015113d608c8080893300a422184591cbe39b410c8e3d0946129402c8e6f025a3722180c3011c8e00a402b84990886115422c8e5f1cd239b410c8e3d094612941828e6f0352)) (q (ReplayFast.packedGroup 6 0x1a247b54a818c0a076252bc1970326165c2d2815d1d2a056a4a4c547080d0c061808fb091df079c12e48e9832e064c0ae484f8c76111c412c48907d11fde30183c903b513de3de86b289c7198433f418d8f3e19ea052c70f0a31021683a835706d2098c2d48597010a2ecc052849d196606345be802f20e6314427184f700ea17cc671862b88ae089467d45f3821e11d44a544f7999613dc5ef907b19c611d42058aa089ef332c08284f70be610345a58cf08be704944a444f79996129467144e3810a0d5c1b4826320ea0294659818d16fa00bc83985970b5212745d984e309ee2f7c0828e1b00ea10fc4a5847519c513de0cc8195041601d407b44e3810a41d40c68b7d005e31441b4835f041a08946398cfb0cc2081c22288ef0515135e5a58ce2831b02141ab836904c60634255c22f19f507c621d8e1a831b088c6288637042e08ac0f88c73192619844748208814b00f40188c5104462df2042d07506ae0da413185a90b2e021427b8a9b04a20294018849d031a01d480f90910956329c842810f129512ae22b8225195d06362cb80310b52127454d803104a22e3c09284d6814b02941ab836904c641d404284f7153612ac0c6847921222da401d84e308e2165c2d28f31104a14620c6c4f7010a41d41ab836904c62a6c052818d0956386c5b68b7504a200642f9909116d200ec5aa862b109e208c054907916a102a60418105015117ce2d485970796103424e8aa0895741d404284f706ae0da41318a9b031a16a42cb85f3079611e424e84aa8be742445b4844909c708945bc44aba0ea021427b835706d2098c80e8a9a831b09441ab836904c616a42cb818c814b0d5c1b4826320ea021427b8a9b04a216a42cb8b9f014a063624d909f16e1029627b835706d2098c83a8085173e2d242a78a9b04a200642d4818d0326165c0ca84b9014a0f2c3148479093a295c540860120f22aac5a885d90b6617cc04181050d0223040548409103e208c70d888516da0f545dc87f709c612ac2c640a586ae0da41319075010a13dc5cf8a9b04a200648488b6903c200ec2238b550c56111c70d8b6d177241e45a88083020a02925dcc199009a01445a88d9f16b12136110822516ca30f45bc462b8c56078412881e5044241fc11282bd16ca199c5bc8fa9170902965aa835706ca213442787f7104602940a18141137a26cc28582ec973f2a6c2d48597006212745cf8b4b832606545a54b9f806209445c74b4b824a18040ec4a9b8b52165c5a68031005e00b424e9073172a08945d78a9b16962e3e84289ba9697196c22b8d7095372e3c5ca8b9f06ae165c1b285a517720bb428e8a9a955313fc58e44f789ee02141178baf0cb62ebc1ab836904c6085c111822b17322e545ce82090c6e07c4474c3390cf923860cc819501fe0a0c468c217173113de042907506ae0da413184f711a22384474822f17b642241418aa7842e31ba474c22f11d232bc01e8a9784463132474c10d08221a02470c8e1045e331a470c5a90b2e1994201840908661274470907904a242645e548e1821a1a0484748d189ee234423b822f19bd23462d4859709360d5c1b48263203913de11184f690df1e84645486390c632fc2168cc290c7105c20d8cda904b196c6b844f789ee01ac83f8251010a41d41ab836904c616a40cb85970b4a066478880390c6e37f424e882510c641bc28e821718be2fb463c84790a062a9a431c21718b520961ab83650646209227bc22b09ed20966b782e889ef021432d810d04a20d5c1b48263032e0664096820909ee3c4431b8dfd0cfa34dc19c8409179231fc340c4791fcd13de096806b06ae0da4131859f0b4a30d46228fcd181a315c27b8c3d1892151c29489be89ef0d5c1b482630b52165c24d8127000211dc4a542a386ca16947e6886e810b0d5c1b482630b52167c1af859706ca16944688a97050e0a8c111822f04561a040428c5519fe13dc64b468186ca16945ca8baf173a13de31b86611f9a2aa2042c5970b5241d42cf85a511a20da41af8a97050e0a8c111822f045613dc24e828b00320d5c1318251021a1a04470808508f242144b48ca2810b1984128859f0b4a252c0428c3918fe328c31b8fdf1f9a3b4c47e8546810b09440ca8a810326295c0c686291106239c47488251e16218c1ea83d1010a10242018b4a91c3426465746818d0232bc314888308f2104476246818ca6094434386610d0230d463f86370c52220c30e88e10da61fe2340c66106ca16946228fcd0d0218dc554c61d10df41bc37246818b3e0fbc2d2854d1872303462b84790a5a2aa227bc3650b4a00f46268c350cc218d47e6861d0dca3ea43408449187e128c00042a386d20d7c54b82870b2e167c2d485a511a241d41ab826306ca425c84d82a307964244112822116f22d9433086351f9a18743728fa90d0211245b684a316e10a8e84d8b4d04a22d241ab836904c641d41af8a970516425c00c85a9031a064c2cb8199032a12745b48629110611e447388e914ae2a044128f0b10c60f5407b80858b6e035c134810101520a8c042839f06ee17840da8847107a21bc27b81a2a1370da41af8a97051604640cc819506d20d7c54b80f705152a6e28182bd1535425e2d48597176e2e04128803121354246848803d00622d72848cb69005e30e254bd091152e425c84e50a18bb2) (q (ReplayFast.packedGroup 6 0x337c5bc87b70332065c0528017003219b465784230446313401c8bff10de308404582f11d8d022e021812b00e2205c0458d9690df3f7c27b4281814a0104042886f05011c0638086e490df18c43448f6b0cda16a42cb83650b4a3b1c6ec8f510e86125c37287010d590a060428631014a01042cf85a51d620a047ef88fd1f9a151c82d8f1685033eb4140886f04562e72437c281008221bc1158c8690df01041408eff088216a42cb8eb1092e0294336886f045631fa437c0850c6222dc437494984962ab245bc4750b2e169445b8b270f2614541158b1d09fa326a45bc0850c6222da140ceff0b5201042cb8eb1092e021431880a50cda2d345b88b8116d211d414088b78ed219f2140c44116ea06640cb801700322c9c3c387931d8e3b4c5c48b8505e214843288280814b22dc5b0804116e22d34052865f010a18c42d48369032e0d7c2cb85a50332085483f8b651e22365447e849716d22d5428b8b7508ea13fc3cd8287170209b4568479b8c620d942d286891ea218743cd878f0dc922de04280a50c6201042d481970b2e16940cc8217045641fc5cc8c6718b63c446ca88fd092e317c28b8bed18d611d455442a38e021e1c37240ff98ce317c618847504962a82052c6d9154e2de2020c2a30db202945bc804106d20d7c45b80ff0516085c4508c6e916f167c2d2843b042e08ac63c8c6f191e19b47ef894885471b64052804106d20d7c6638d71054513de1158c8e85471b64052804119fe06640ca84af21262f6a052c041010a0da41ab8631014a097463a8b4d15aa0a8c5b68b810ca606640cb8f1116d200941b4835f0cfe19f422984af16ea2d44844828704120bc427b8787171113de33e87690cfe10242928281170a13dc6e58b65116e2d5256acb810332065c788836906be198432f865d20ea2d84143803904da2b542298e2295ab2d545c48b6d16d2167c2cb85a516ea150c28b84ff0a4a2b5263ad079008231d4330865f0e7931d683c836900820d7c14580850c620a8c103873d842e0f9663a8c63095e2f12151c43d0cfd02960428199032a029415183e5020203dc39e43e580820da41af83e51ae341e414543e59b3e0f9404280a5054635c484a8217045641fc3418dfd067a316a6cfc3e5032606546b784cf03b535c604280a50b523b3c2668caa9adf254c683c9611a070a444a64cab832606540ec43e5810a18c43588617009a0f9404280a5054632ac5cfc223045630d227bc79b0cf90f9627b8084814b18c42cb85a50912112470683e50d621acc30b8dd3014a3e62151c04117020da41af82a3050e42245a884af1e022db2151c041010a18c415186b30d5e185c1b4835f173e0a2c1034b9f8cfe133475542a396d22e04318836906be165c2d282a3173e2d84143826d1a0641bc6ca8b8516aa14742818ad69a071ef4655c35706ca37f483a803905d12e7e1ab83650cc219f46fe907504121c4401c830186720ba2151c63116ba0a8c330907e854708845b2804d8f4219f2020c0850d12010402686310d5e196c33e818d8fae1b1a026c08500821b645bc8689042e088c1158c6f189a323c333863d05461872020c0850db20da40cb83570332097431e8f11031a01345cf8baf195e006c086830119da085c1158c7918de323c6838667025a08246ea8bdb05e23084020852900e2206440b8ec901163f047b38d031b962ffa180c3010cce2a9a180c1f1198e011c086801b18f2341c10b822b18de323c6ea8301184131e610b822b18de3f34647486f845621bc33e4c3d8cb61b1a5cfc08506ae0da412e8b9f187a169432d835706d20974042863d0d120d943c98e04987b196c31e867c973f196c042835706d2097431e87870cf9013636c80850d120d5c1b4825d0c7a06340cc81971e222da45bc865b1e022db45cf8b75002e187401c8b550cfa13fc3b4804d16c2014c3c38b7516da12845c4404d8ed22dd45b68209025a1d0c5a88b89009a12825cfc65b0c7a114c33f418d8332065c78884091c3606345b68b6916f2103432d867b0f3e2dd20c6c409173e10442138cc71986196c0c64b9f8812328c657841b0cb619ec3cf8caa8db302141b4819706ae066436c8c3d18f22e7c788825d10fd2e7e2048e1b19b610c4214841d173d336e5b6840f16d131e636c8197033231e47888cdb085210bc6534cdb96e210845b44c79845e22e261ec22f11721b642048369032e0d7c0cc8f11045e2e045b4840f16da03fc5a8828b04de274a07fc36906be06640ca80ff1de60bba36cc22f0db12e7e65581f1194521fe31d887e8f6f04440868ba68e7b04240868b8c8db31cf436c8b750b3e0d7c10c822d0c062d845b28fcd0f461f541e487f28e7b2e7c36c8b75010a1a241128219045a2d745b08b650c7a199c104812d1f9a37541788b5117122d6432580490f6e07c45b6852d1f62224436388a70f8e1cf4369861c8f6f2d345a8810516d216a42cb8b71092e049c3db4bb98cc638525cfc19703322e7a36cc19703321b641178b69173f3c4445cc22516b921fe2448ff68db3153c04283cb11721da43be87770ee208bc2cb85a516ca2e145c4863910fe1b643de90370a2d2e3e02383f6917308bc45c4b49832e064c01c815c917308b43128b4d16ca0094112821916ba2d845a488b91f822d546e58b8496933f345c4864b02e12aae70a8b889537) (ReplayFast.packedGroup 6 0xd5c1b285a5048a097431e8f6b03ea075c356905f0547385437241d788e212245b48025081a02a440f88231eae22147a383f6831b006c0318b590a4e153c2cf85a507de151456c41438a9e035c00d800b06d20d7c2cb85a503f209ac142907f043208545bc8b650c6e36540fa8b5505b62e1428c8501139d010e0218143020a04245a641438086006c0a18b4d171a017c4684143808604040c98195021e04345408b708087006c02b805b00aa050c0c68b4b00862e8c0828bce831b06345c6810f17a50636082810b174d050e5c98105177d010e00d80550086015c2cf85a500b615140c98101032a07640eb835f06d2016414285270fc203f484589d080872eac0828bd680370104042801b012e010a07fc60509b9025e31d803108962092021c01b031a00b40178097008601040c98195045a089407f907d186a2fa47e68c5702862d2c0928c4903b21dc42f68566828741f407f8225028610943368dab1891063600d80770082049400d4143844a03fc2078c3e812f006c36c8043195e2ebc00d804120f62f6c08285970b4a2d2c092851f19da145c39b8bfe8087010400d808506d20d5c1af863108ae19fc32d866120ea0a1c017907704ba422c1b4835f050e2a6414e812512a5010600d80850b52165c02086d9092e010c04b818d0286337a0c6c01b032e0664838809700e1061620a84211945025e0cc8197002e025c0c280410036010c096802f044a2f042528c3e812f061404280410b52165c00d86d9092e010c3338143012e043c0cb81930332065400b802f031a0a8c23a86cf110a228c26485ed080601d40ec42a3805e03fa0c6c42101fd061604280410b52165c00d86d9092e010c0a1809706d2065c1ab8199195e11d400b802f04ba252462641438cce1a240a140978082010c33380850d1216a42cb801b0db2125c04b8baf028718c47a8818d0d59025e00d8197033241c41128b948087061400d81970332010c66f8017005e01c611280008087006c038801b0082061404b85a90b2e1b6424b836906ae097483a80430cda1cec07f85f300ea100a021c5a90b2e125c02140ff995e089461c40438286010c23a85f300ea2a842058421198d010e0218ca2812f01c407f859f0b4a0a8c04b866d0e76092c626822d186a3f7c7e684070806110c2a3473b972a08945d742a387de050c12584a318a9061600d804106d20d7c0cc81950cc2081c145811901ed03fe5d3824b0001025e2d4859f0b2e16945d1824b030901163448fe08083010404b801b0db20114204907d0b52167c2cb85a51dfe0a8a022c04506d201041ab809704ba006c2d4859f0b2e169424b907d01fe1114151c2a318c503fe83e85a90b3e165c2d28eff01fe0a8e1068184808b025c5cc820d172901060208045054612945c642a386d201142d48357012e0974020801b0b2e1cec36c8497054611d483a87b704962a8403a85f28f6f12945e046d9832e066436c473b832e066420582a30db300c400b42a3894a2f2a052c40b195d025e00d8071832e06648384045a106006a020c01b032e06648388c67041a000200dc04100362dc404286d9014a025c31881970332085c111822b18ce00040388c8680371cec00d86d90082029404b808505461edc23a8ba3008a050a3dbcca30946129465b8bcb0d12196c3658283042e317a151c01b0e76010423886d9014a025c04285a906d2065c1ab859f0b2e16940cc8f1104ba20cc15184a3044631520a1c14317451cee00d84710db201040528097010a0da40cb835703322d345b6847516d23c4412e88330e75006e04286d90082029404b801b0f6e196c3448b6d0d9612945a8828316c21e6c3fec21516c91ede5b6873b89462e0200dc0a50b52065c2cf85970b4a066400d84170846328c78882a38446061200dc041010a1b6405280970c62065c0cc801b042e088c1158b99172a2e74038cf1100e1050e2518bb6808b12944708b8c8087128c65b401b8446010436c80a5012e02142d4836906ae167c2cb85a5003609740c286310946315434488330d5e3d54022907e8037010404286d9014a025c318801b0332065c78882170456318c0388c828037010402187b70db2029404b80850456006c0a184a3094a3f942d483690b3e0d7c2cb85a5033206541438be2828706640cb8f110c6201c63308d370cfa1e9422e401b808e006c10b8c5b201620840548bc9025a128c64b40438036010404286d9014a025c31885a9032e165c0cc82450496010c40c88171d923d5c11580711e22125c4198199032e3c4483a80390286128c6418ca317ee41bc0c18cd2828732dc0a18c97030641bc68b40718b52167c2cb85a5030a30d4023907f188a3f346068fb118ad011632d819706ca16940cc8f6b002e0f6c151867a8087010436c80a5012e01c402380450086318c60c8c45050308ac6414071803601043db80708287315464b8d95180d025e2d481970326165c0cc8baf16f2337c663801b0f6e105c02382810e76092c6268f11092e117c6578a65012e005c01c8bff20163b243fe8143079d1cee5d78b7919be331c3db8281008e105c00d85a9032e064c2cb819904463134788849708be32bc5328aa1002e00e40f38bff15c2051c038873b079d0a060cb819908ea21bc65740a58db2065c0cc828116f20294437cf11152d029636c80410502))))) (q (q (q (ReplayFast.packedGroup 6 0x30a2264d017003502960528cc686a711642a1404180820676005802b003501060ce84d702ce167c1af83650b4a1324020805500b2016c83e86310ace11641a987a51efe0c842a68e8b0689159e0b3859f0b4a151452b84ab041a001a020c4d700ee047c02044c9833a135c36c863b02ce167c2d2805500b2016c840907d07aa3dfc2a68007041a319c39b8bc4833b135c31e81f304b6006c02a835f06d20164142804309920f540ce908b00e62492264c01b00b6016402a84c90acd135e092809702ce167c2cb85a5010201dc22a8457087e01642a28a570a2e12ac10c8caf17fe331c1fb8cec895716942cb85170b3e059c2a28c6b18c6317c5f683f78a4e13fc51640858f6e338c26b808518a20fdc3158b7c87ef20cc042c3f7001600d404243f787ee372c26b8409103233ec3db8ce308a633c421e8ccb08ae2df402383f7180612ac65984ff104618dc0fa82db192620948118d12904b1dd425048238ed21e0c250801e87ef1edc67184d7103233ec22b8b7d087a332c2558cb308a633c431b840906ae0d946878fe911023d5c1898d130cba208c0fa83f705d1208e26b87b719c6114c25585a50b2e14545a448198956135c3db8ce30b2e16941178b7d08aa206428a8b490f6e338c26b822f16fa115467884ab196610fc665864d0c4a10240cb81991806009c7de88811eae067c6128057002d206626b87b719c608bc5be843f1996115467884ab196618942048f3d19261df440b8c031bf60874292852718e6344c6238c24902f065c0c982e302b512ae3db8ce309ae112c5be84490955135e3db8ce309ae12645be44d7845e33ec26b8cb31032002c3db8ce31b420da41ab8263044618bc62844d7903200fc00584d7102e017c02c8bdf16fa04241178223045633ec6288c930c6e20940fa481798e6208c63984d710321edc67183690b3e0d7c2d2805500b6015c5a58bdf050a332c6128cf10a8a09ac2938acc89af135c5be8411199620640058827102d135e40c805b1996103467887b709ad2066042881919f641d4015803516fa08a4628482186d20d5c0c98199019a034401a825e903302143db8ce31e02332c0918eab17be12bc46e8d0a8f6f12e442687b7176620641b4835704be047c410484d96fa2064419c22318a1209e0cb819900ce005a3fbc193032a1fda410c5a90326165c0cc80d1019600dc24a48198f6e2ecc0cb8199006a005c4108ccb104e015440c4827894a2f7a410c05b10332df440b882100be019c40c8bde904b00846ca82db1806343c804818290431edc5d9881f806a41d23dbc095103e2f7c41087b71047085c5be482198e6017c00d47b7903e2f7c04a87b6903f025440f8b7d094a332c02d8084903f025440b801b00ce20662528cca902f085c63947fd8bc606d23dbc05501091e6e33a8ead0d9d1e3e2de83850f751cee74083c28e6f12a42528cce8d93019c45046578b7a1eea2f9cfcd0a8d13262648c630432331a2b3cbdb04322f12264c4c9094a337a264c219094a319a127c19703263f420ebc217045e31ba0c6c2170456316a054c01b001602a45a8805f049e0d5c1b481d7049e006c0548b5100c2017c02e863116c20da41af821516ca0f545c0828704da063432e83f78f1e19f21eac65b0f350c7e318889e849f006c0548b5100be093c5b0418d96b22d845b6859f06be0d942d28b890642153429682fb157d02a600d80a916da019c5b0818d049f08645bc418d803602a45b6806700ca0da41ea8b59169a020c01f800b06ae093c318818d04ba0c7c0fa43d58ffa2d8218fc2b711fa365416d8b7516aa2e14280812b0297008c0a5424f803602a45b6806706d2002c1ab81d784c60636317907e8287122413140a982862dd40548b5d109a0632054c18d049e02a41378b8104d23f0c0eb8b7905e2199c00d806316b2050c5ba83ef169a010c18f8b6919b61a045be86890c7a1b247b587c70da61d444768b8883af006c031800b06d20d5c31781d704c502a60c6814316ea2d3418f8b69004a02a218fc01b00160da41ab884f04c613ec4268b5c8153006c0218b4d02862dd4127806316b20f541b480d706be0a2c0c6803f0402002c0548b690c02134c20484530d022de45be86250d120fdc4408225063e2d74279863d11d21ab40fa8b5520be060c5c243f79eae3ec455540a98036010c5a6814316ea093c0318b5907aa07f40c6803f07ee020c00585a90b2e11c424e84c90cae02a2264c24509910fde3008083007e002c0c9800302562d544748fd30a1e13cc5b48b850c5a0c7c440882701ca05a44fb43d5849e12bc5c08667169a0da41ab8ff104c62df412889b0863f2da41e983d508120c7a127c14316ea035c1278127032a064c30081db16c20f243fe424f832606540ec86010319050e0a1818d894a2dc20a1c01b02862d840318b590a4e153c2cf85a507de15145a6836906ae06540c6826904de2e04127826316fa09440718a8283af1a24333835f06ca18c43cd8f511ed61d0c18d418d8036050c5b0806316b2153c2cf85a507de15140c681d70a4e2d341b4835704c62df412889be83af0da406b835f0516006c0318b4d007e002c1fb81d70993092c81c8b5c83af21fc5b4840d16b2149c2a7859f0b4a0fbc2a28aa303ae20cc23043f786d2035c1af828b0d12006c100806316b2149c5a6803f0016) (ReplayFast.packedGroup 6 0x54c0624aab81b20e9c5554c0d9d42214a603c6d50ed609aa146c1ab01920a32601c063040d2ffe39082e897ef05340a9801697e31b9c3bf4bed871e3e425f4c68904bd2f8e1c68363059e097251ccffd1dda017c24841a983523bb403181c0934f28e40b589a697bf0d8c1aa82e697b703c400b4bd788c612242304bd3855a1b92135c26b03052f3e17382e9007207ca5e5c38d02ae171c0d7825b05d52f263a2902e978b0aac00b4bc19d120ab430e4a838b860f5c5418514977f172c0d74bb7809e0bb256ac75715a92ece01a82ec975f0a1c5ce828a974f0e3c0c982a9174d090e235846d04852eae11f828e974f0ef43d787570ea22e8e3b1836e973f00d47c94b9d80be08225ccc2ad06dd2e5606c81b496a30e345a84b9380c63bb25c0cf85170201842314b8d9ef212425c0c0551f092df601b83ec96d300540c44b6180aa12425aec05904052d5606d85e103692d4612f82c985920dba5a6c5eb077e1f525a5c157035d2b86362861c95b30b241324ad58ea21872568c23d1a2925262bb8948959b0e6c7484aad90260f0a555c5dd03692aa61cf81b4954f0e4c064826295471b0c68a4a9d8726032474b4a99876e0dba54bc16b0bba06ca541c5a1092929961c68157019206ba52bc57702ae25224f9c5bd208d274627d81f3005e11924a4c3d70a351d0e30e874303fe0c624a2c36304c9249e16782648dd71bac46747438e861d2c30e48fd8f563cda411c5c71045138e22b84e291db109c77e43018e2e0c02470c6491d51061614c8d02814b0614052447d897611f2340c1050d0123762f18e7291a3009c7de48b98ac23b52426c3811099205e2f188168bb70e942ed4507870a141a45bc5b52029228e2138fe88307009c0c148a18c6e07d243fc0511f61127e169849e87e318fc1f844fb807a13ea42cc45110b11016033840490df00f47cb484d8b7641b2419cf0d1c2e0972411c04f0c7a07d440ec155035d0c06154815706012066137903c902f0eac3e64807870a16f441e8e8303463cb4429480182ce3b422edc5db1c791fde2f18e7f122606cc17b87cc899316ec26447b78bae17d239fc38d032602f46fa8595035d1cf62e985b30be91cde5d68bab0b5514be29781b28297020c0a546d98bb21eac2fb8f3711821adc73f8f8701ae06d2317c5f51e6a1f32044c28705160224765462b871a39a4173456786f21bba283c5bd034913de01d85072001135e2f681dc899302740d24491877e37ca241c483092216aa255c1171f71127e09a8dda87e300ec1f843f787ee08bc10b8db687ef34a410c8d2e87cb1a241eac6650d8d0d7e2ff87ea854703043564185830a32fc2078ca685033dac14241d78d5a031c357418d924e051c48f40a99d7e1eea042c4891e190106042818d0082075c054804f0036019c0c68041015218f4027801b001606b40fa82db03ae017c1178bdb198e18f41b285a5095e33fc344866705463daa054c22f152d01060c6804101522de402788b8835b08bc27b418d8c6206b432e818d0d121cfc7a8418d87ca013c02080a906be06341158c96831b01041f2804f01520d7c00d818d00ce0a0402f84af04562f221afc1ad0cba0c7a0d6c1ad00820f9402780a90036018c032805d031a0f5439e41ad87ca013c02080a9035a19840c687f7035a0d7c330859f0cb61f541fb83e50c62013c00d800b03ea0104054818d05b636542d2865f0c5e165c28c868307921fcc3f688af1b62181422e43f787ca013c02080a90cc21e840c641ad863e18c41f2804f0036002c0fa804101520da41af83650b4a0c6c0d6818d00be081414586890c3a1c14372404f806a013a1f2c04120fe19841f28b5d04420c7c5b243e5808241fc5cf8661063f18c4026424f8076093a135c8071d69067622987990d0502960528cde809f18f412d81f28083010402b8dd70035010626b804f099201040ce8b4b08b2216c02a805b063e0f94135419d805a01040ce807d0102015402d812507ee09ae6438bc9094a320a0cec193032e00b40ad815d0082165c2d2845708a2111428a88170e2e3d440ce807304d506762cf836906be0a1c2d28545032a03ec00382210955013e26b86310082167c2d2819d009e2d2c22c807d0102015402c805b063e047c24f8f5d0ace15b42a6865d1539159e22c88008957083462d449f87ca2fc46438bc918b6320c5ce8c7f0816207460943e5842a0f92027c19d0082013c24f8451088a12ac0cc819700b2005a255c62b042a12aa24fc041033a013c2cf835f06ca16941fb8f5b00f60c5c02d85450c5608546358c630a4e18c40ca8221186207cc12d80431bca25121fbc59f06be0d942d28125023e006c02c805b062e151424f856707ee18ae10a8c0e8acf0854635449f842a318a1fbc52713e62854179841318cd013e1fb804f1eb60164135c11f0035013e6098c8b06d2167c1af85a518b6013c08f8119050a006c5e4826b00b61514641852713a10fde6458bf11826167c2cb85a508a2111428b8c7f0a8a0fdc641404f9826013c6458bf10b3e169403d805500b62f242a28c830a4e19642b380971c2e321c5ce8413093d159e6458bf10b2e169428b8c7f09fe103458544d789ae010464784c9042a31ba26bc041099208b410c8c5a8993016426440418082132402a805900b6015c6078bbf1832086461083d5095e)) (q (ReplayFast.packedGroup 6 0x17a47df509d876a427286dc51f005a004c0b04eaf854e3aba86cc03904b9435e1bc87baa1ab1d0427685428dbf19a436f44bd8d7e12f2435c035035d0b0e09f82c285ff0a9c1cd908510d60bfa865c39506dd422e235849c919b422c466449d8b861274865849aa1a718f43564eaf86fa3abc84450d1812211ba867c015002603e2858c745216143363a387d4a1970f5c26d50c98b8616ac242851ca18f1a4c09446dd8dba1c8a862ce9f10ed1b8e37184ef0569430e1ca86ab20f622ba84dc3af0712426a860c72f0df531ae1d08c6aa17f1e2485f42fd854e0bf285fc7950dc942f648e87ce85fb0c9417e42b38f620acc1b750bb9cfe244c62b50b9801e3dea857c373215d42de38788aea1532334429813f215142d68448ea1116d24761c28917123a2ab68418aac897b11a425e84b49d5f051c75750b3855e0c6a858c56d1f7d42be1d090ad86620f0a64bc3b9192d42ae32f861c9dc7002c07c43b7876e3b8a7dcc3631f7142a63738efca1070e1484150a78282051440450a583fa0a12851c2af06dd427e01a88a0a13b39fc4898c5f06c6315a84dc2391d3e245c4238c56a13318dc0945097a01616847a4509390862444749509189b60002389c7130e062b82847c6611739422e15e8852a1130df42db8147034542161cd83c29d3f0e142de883d1d063a7a62bc3ab18ad2a5e1d18a969ff71bc46064e9f8a0e3a7c3dd4e6f8b7a39bc7fd48678d6e2eba41fc83d03451ffe01e87fe857f20fc43382bea10720f474188cd21030aec4294eaf9d5e0b0a83fc00f002601da83ec7130c3941ee131825f060700d41814f17844a088c6a946ff806a00cc17246fb9e2e21d2304c6ff0c121bea570c6c315c12e9e0c9839107760aa47de871b20be2e9c3628b4ca0f3199c36350778016057283ac3911e5a1f12839cf4b1fc941c6174803905cd41be0d3888e8fef0e943fb883aa0db178c1d581b2a06f0e4438e85c50f8940be1d587f68ffb0eac3fe4a4587c2056476d4a2f8b8612742d0851c942f3f9401782e48abf2914517855f142d40b64898ffa8b3316640e04bab8cc62eac00b40b3847e02cc42b5029819e06ba80fc6370c660baa80ac6b701ae0a22806c56b09ce402e1eb8edaa01305ec8144fff8c721aba7fec1ed05d53fde06d88dc98d731ac3e74fb98fa23ee27f5c1fd205201741444fe98bce1f527f3c28b050e017c7ba4fe585ca3cdc0f94fe19d4607ca7e9c63d0d5d3f4615487150e0a1d0a7dec7b31fd53ee613d83189f63139c2b585c307ae1452738c9131ce21eac1d181911cfe244c3fe82f901ae04c411a828a9f5b3b4c1444fa982f605d400b4f999f26018c1424b5587462d5217cc3a50bc6205c17c81b297331ec45cc4f97806600d41754f9385160a1433382089e1f170c7874f91911600ac00880ca8dd31ba43fc4f7f96c201e2062c5cb071e03127b3c51f111606ba7aac83d208d3d46273851d0a3215ac70b4f4789de16aa663c3b7198d2fb638b8bec9e631c5c2e38f30911f3cdc44782e498bf178c1d58e7f1226317a79bc2e50c820ba254cc2a915313cc60ab8efc9e5b0b9c31e8bce9e2f244c40b4efd8ada3a12779c5e903813bc63a3831a9ddb21f44294ee98b861252771c5e902fe070276ac1670eb23102769c66b0ebd303660689f29da3168c2ca85169b43196c6d04ecf9d1e0f0a297c5dd0a5d3b2e36a826a9cd7177c73548db91ca236a75ac05500b20a12758c36305a2097a756c28b15360a12665c38d03ce332a685c38d03ce342a755c51f005a004c0ae4e95813a0682745c0591dd13a061c284c89ce708ac11782171c61350610a8d409ce31adc81e4e3d8e5a2372711c3851199385627687410e0a2f4a706c7930fd538165a6878b0fe937fe22b80809be71ebc3f54de5835a2de41168b649bb3103c6ae4cdf8756337a6e9c2a9062d2d8602b8b609a2f025468b4c55870a16f462a4db796ce08b45bd4dab921219f46d0c65d0fa9023e0478f8f04c529962e38a649b3f0dbc2d38ef69b2f19ac02f82069ae319743af44f189e216aa631c5dd0756176c0b58c629a5f0ea47cf4d29859e0dba68bc8110a0d344e02a8ffe9a1f015c0c44d0b80560972681c05d011d337e11c82850d0a035c35b8cdf0ff918ae0f4862a99ff015c02a81c099f7015c7bc800f031133c614582850cce33b602c820899c700b41754cdf9cfa40f263fc3bd18fd336e351861c99a73e8c7bc4ccf87763a22665c0c304b9331e3a6817f06352d2e2e38b4a997f16e423b87ba996f1fe47714cb3a00e22d410180630a91323e1548c3f1bea1ec46474caf847a097a0d4c5eb077e06a2653c2ab02660b92651c3790f71325e3ac87d49927165c8168040991f0aa46fa83b50f661d0a643c4fb05d525161c6894505c931fe36286c3178131e61de86c5050e28e63358b4c835328e40d48b4c98eb1ef41754c7386ee1322637c5df1ce131ae556891c98cf3b1c2a44c639cfa06ca62fc8171bfe06ca62dc5910b42127261cc3a11871315e81e8ef10ff931563dd8ea10a0d31463498900989b163c8064c498f6608f41b74c3f871a07a438a82e6972b178c5ca4c39920e244461ac7f7155930c602a807a977f03245df4c29812a3c72152c2a5026130961d381b49843065c1558e88982716f41c28c0d0345303e33c87150f4d2f6e0798bda818b) (ReplayFast.packedGroup 6 0x1016763908d080946666828cb11a1230046bac6d505751bae3d987b11ae91a6e47186eb0d35465e27e8b0ca32b1a544675147903614348a351918f661ebc83c47918f621ebc3c89190a327103c0c14f8b8f621eb47c551918cd214d43ae518f99761ddc656518d8f621eb48c64ff38c4a10a47f94029807a0dac1ac80288f3b1ec43d682db0f3a1c8a8c6c2db0f2e1c8a7c5c2db0e45213e1e48f8a8da31ecc1b583610f5e199410582850da100a6014884f04c542ae3d987b12155462e3d985a706da16742ca8cbd0dbe32928c4c6430f621eb428587950e41461e8a3881aa30b11e41e851838f5e0f528c0c5350ecd2bc6677841d16ed0bd617a8af0a2ff1eb43d786030fd545f68be8b77198a1044656517da2fa2dac20d8ca4a2fb10342138b6ea2f745ec656842119b937ce3d68df2a2f710942158ca8a2f31dc43be8ca085af0b5c13151778f5e1b1a8bacc8500a631728b9cb1509762c1a8b8cc6900a633028b7c7b30f6218728b6c7b30f62190c30e516b8c4e13f423983cca2d319343278c64a2cf3324658841116f5188e3128623197535fe1268d7ea1fb016487e51658a4a195439c4dc9859e372215dc2bb04d53cbe2e189619e5e14724a6c94d053625828b1c7b7115a421263fc7af18fd45861c48e9ea1f70ed487d515f907a3a0c43988fb91f6214a458c32b2109182e010862907a50c0e16d83028acb129c293860b0aca1bf447888b0a2bb0e347448c490d9544c606080809ee3149c2b24ec58cb23dc2441c479004a3b1444150278bae44c4813515b8bb217dc79a881692d716842c98514898744744b284c312d545665188a430ab6286283bc5c30a293a1600990768b7f16fc2b48e8495b30e341b18ad88f1b41ac35687b30f191dbe651876f0785455e3889132a2ab16cc48f4d158d3e34528a9c6a50e321f127cfc3ab1f3d42b61b990aca2a3174c2ab85f4a29f15c40ec510186fa068a74ac05f212931be1d4862e954716ec74a4a578e2e295a1b4c24115450d5e1d48c6e86030e3c180408b86d20104349835704c5007600e808a8db30eac36c4fb7871e2fdc5e282ec9a970ddc6a54e37844a083471b42b3832e0aca315c6330c5535ae2eb8fb70be9356672591011ab210846b54fa78ac23e9a8a6c01502b93b3e1c081a49c5707b43224d4b9d9e06926a0cd411c56085c6a54d4184563502546c5d70bb2174c546514b8a1a3ba28a4c63f07d9451e28582e8928f175c2ec8946a28b17647ac514380c619ba750cea10f5145060318f949cf7201c28383631cf544fe156870b0dc923fe1cf88fe984b09bc3fe40d981b23092085c109020a042c691513d918617da68fc111021e347a89dc0110016032a6bac66d0c3934b65278561143d34966928d2d021a35d25bec49316f94486890892ca273311c2a150eba1d637026afce4b1ab2357c6b55119a23235ac10c8d449a4b04140848d24a26f16842c98518a26b0e040d1513387221f12898d0ed12353ede7db88c0a25f175c8134dcd855a3732896c20d0446350a895c5cd0f8944a622f83d90c39449e1d088fc820f017c083512586c60aa45d75123801e0aac0a88fe496970e3c5a54e69819a079c73486fea2134424496483189d620c2709c2ad1c252a660ca8a989b6f36dc115822f1921394e1bb81a49c97392c72984111cb5357e2078d5e9c9710742148e4a9f1b3e5c7c651218aaa24ca83ec38f17ee2f1483e4107a07e041c6204d8b849a092c6c5511fa23e08ac1168d6aa23f35441178e44a23b13142638a10a23718cc31b82e6a233085c1178e3895fb16c42d68afca22f00ec1755115940615445024a6b8b6616bc2d68a6a9d630e34758493da0ba24f2739c39120be1f12317c5d70c5d34fe7399115043208b469f51159ce6351c10a8d52a227172424a44f1855613c2888c79705d913c61b382ad09e1443e1c78bc517ee0ba2886d10d1a8a083469c510d8446085c6f5510b8b961252884c561126d034e37f80d2a20f02ec00b4831855620c26f1c63d1bc54416623828894db16c42d985af14d9384e3858dcc81eb003400580f49587384c49b495d92ba0a8414b8ac292bb257414a895094e716c42d985ad14e51f561a887d4a20720f40d251019cae398420e8d6296fb18ec5be50ff80b643f6017807aa093176482481b2a1f72b543ea50f78aba263a16ad0f70aae157451642c985aa0b227d5c7af05523eaa87cd0f921f6084c1148d44a1f734e410f8deaa1f3387c6b582111c7143de51e8551146543d61b1835505d943ce2f681de9ba7017402f8dd2951716c42d78a8aa1e30e3c0c990ef978a0dba876c8730bed43ae084810b1ac543a630c86110e41439e4d5855d13493a462b383791d2143962ec839f21c717dc77081b4a1c31cec0da4b218b6216bc2d68b20a18f02f40ee507d835e005c2c8813ca097280c2ae8a0a9b7717641cf904a917322e451e855514352ffe79b8bfe9b3b21cc2c14d85853e26c262bcdbb1aa2040c6c24b6980222da24fac9131cfe08e41da8c568e071c0c83e46e1832a1b840e04657870a20f474185070cae025486342c38dce0b0a4d3c9a713e91c8e32087228dc30c3c1b742f385e63672187c30f0dc13b8e0068ee2a1bf003400580f68dc304e42efc6e1056912f62ef80dd09792efe1c98bbe903b171c1c980c310392e561d48b94a1bb))) (q (q (ReplayFast.packedGroup 6 0x2ff40f686110eba3df43af45b587de1ec42d187af0b3a23e463680530306140c44086cd1eae3b142908daf0ec233d417881fb0d7e2cea24cc7851f1511c601782d920fe058220bc6250daa1dac33a88d91d9223c47f983cd0df246545bf435f992236dc10a823318e10676135819c84e31e8c138426b8f5a1ebc1e486050fe106760ce807f093236da0cec19d00fe09ac13884550f460d7c6808b7b192246448c0435f84d609c43d18455033a0d7c3d987af20f22e0c1188c9886bf09ac13887a308aa0d7c5b1823118b90d7e10e821f16cd09ae0ce807f07de00a43d78cef195a33d4230802f06be3cf467b86d50ed63a8c0f681f517fa0adc135435f8f661ebc646821d20f231b20f6c0391af506760f687290d6e01fc1f7819d0cde184432a80290b3a168c1af8cad0a86189420b84230cea236446b8ec91eae21fc60f8063060a3c4c5fe8183231a33da211c7690ed60a5c67b441786be07b4205c22d19190d7e39486b700fe0fbc0ce866f04e21e8c1af43cf992a08c45bf435f9b6e08ce0178455205507b639486b700fe0fbc0ce866f005233bc13882330ed21e8c6489199007212bc5ee805f03da36da0cec19d22dd08ce3ca827083db115403e419d80fe0674320835f0c7a187c32a802903da33f465a8d110cea236446b8ec91eae464c43f84af180a309c5f0813300ba047442a83c70a422e3c5bf41ed80fe06741af872909720fbc014859d0f5a1ebc2d182330a9a17fc13887a30ae615b458d8b19161a2c543e485b50be2230c74188b715ca07b47d78db686bf1da4138c7ad0f5e0d7a119c6870c82187c0ce86550e5201fc01487ad0f5e08cc68286d50bfe1fac3d18c91233200e413888cf111909c6394836106ce21fc2578c2317ba01740998f9503122f6c103831884671a1c32a87af0cea235c7ab88eb10fe12bc3fc86d5185a2f9c02e82330e662c6c360845504d22e1c103821f18f508ce5898b8f08aa2e1a0cec65500fe00a46778cad0c4a45bc31e864119e633dc34386d50ed632da03fc19d08a601fc31b8029082e09c414b8233195a33dc1e78bfd1b2a08ac64643cf830622047ab887f0846307a119c41700fe00a42928313111a22447648ebd04560f3c3b688a3046632046ca8bf4879f01fc20b819d08a61ca41388637052e08ac189888d1d9200a465d8c9d079e365427f8c0a879f008430583cf081611c420844cb89fa2cc2138c6370f661ec41384423842e08ac6368c451919105e0ce86370f661ec41388637204618dc03f867d0cc2085c63e440b8b46165428a859d07de150c6888cb519e6102c00f42978f621eb46e58ed10e4106760ce8637113e00a41b583611a6e0a1c567829712c9067608e807f0c6e227c69b819d0827085c63b419d895e085c5e3407f80fe04946ff807f8c6e01fc208819d099618dc3d987b10c3a1eb43d786770fd506763418d3716c608540ce407f882601fc5bf441388ae379c202c08105f70dac1ac840480ff18dc1f7859d0b2a168c5b5862900fe2e1c17d86830cfa114c32e851516ee150c5c5840b89fa1db42928b3085f70bec3c38b8a85f72e1c5b5863707de00a43d987b10b3a16542d187290f3e14545bb854309fa149458582718cee18720cec7a116cd01fe5b5863700521ec43d68dcb033a2d5c7688b770e421da43c18b8b0a4a37ea014c40905f601fc01482711e1a45f42118413081510463d987ad0d59102e2058417082232a2205cb7308162daa211c07f081209c478682fb005245f45b78ca50846104c6604271805201fc17d840904e2206c8be84130c03169c2ca87a484e3169c2ca82710c021e9624b804f0929180603f82fb04e245f401484138f5a1ebc300879f0fd509c61388029007218dc0f9807f05f610241b583590afa104c042842d8916098a209c41316de33042168cc484e300a420482710d05104e3d28b7308262dda3d2c41708363372138c02900fe0bec2ca85a3081e1ffc138917c881f0d642ca83670b461c5c28c87a505d100a6207807f05f6459c5bd8cc90836105c578802919c1103e17d807f15822d4c5b78419081e2ddc0148b6a96a70bec03f8ac1085210742188ca500523312560cf6116e6107466044058242098a03fc40500fe0bec1b0836b00aa016414287af01fa2b046608bd109523342560c36106d60a143d780fd15822f5457fc4a317c92b063d780fd095e1294673440588121262014c02909f50bee20482fb215610120f7c36b06b207bc55fc1f50c7a098a17dc2fb1afa08bc65889159afa190c375919c8ee71da43b9876b19023e2c65d440585f62dac32183158dd62d8c6be821916f50bee3d9836b0b4e1ec41b6859d06c216543d78367080a189421483150dd61b7c30e86470cca245401f806500c2016c1fe8b5b06420a3c5a98b6317162e0c17d8277157e2b040fd86b90e663f2a48ac40508520c543758409122a1b4610c8b62862b1014212842908120bbe320863d0c2218941b0836705de2bfc01f806500ce016c5ad8b6316ee2dfc5c38b530c9e1b445c1868704ee0c545c58791062e423218ac6d505f6183c18a81fa880b35f42028b7b081242ae02d89149afb18dc8554405884e108c2048ce119de10146be919b1d8e467610b8c70a3371e441b083671dd60c82202c4091afa32441b08367080a460610d8c70a11b1ec43d786692301) (ReplayFast.packedGroup 6 0x189434386068823000c6608d7d043233821a9c003198235f467087b10f5a19046e586eb06a6067e3ce819e86a731a410e8c88833b1dac3bc877719d632243c88cdc8007000c24c8353033a33842088ce90ac611e2305c22d1911158e014804f0c7a08bc116821916e63224634802f10ba07b40f78ceb0ac62fea23cc353000633940ce8ce108f2339c3438499082233a4312864d005208bc116821916e63224634885d19d61b543b586079cee238223cc353000612640ce8ce1082233a4312864d005208bc116821916e63224634885d0cce33ac6ea876b183a19d47e3887e882308bc1168b731e7a32220cec0030c0218dc208863706a61264001860107de00a43d987b119ca181c67386530d0e187432e866119d631a48b8819d1752085c5b984ff095e2f520cec6290f5e11e40ce88811eae1fe47628fd90daa1cac3998cdd19d21e6459646078f66196c8bb43538f661ebc1a98c3d0c0d045608a888a8c0f0d4c24c860708e611d4001860102e233f431686588c0f0d4c24c80030c020fbc01481710d76196406b8b0708be01541e381151762182c30346bb800618040b8835307de00a41b583590f5e1964316809504c61aec0178fe08d77117c58346598f660dac1b087af0d8e03f433382848c5b04b43118219045e13fc5b1462384322e6a305c769012a0dac1ac82630f621ebc67e8bdd0c520674128812d11022acc6388f571d8a14843968e191a11181e04a836b06b2098c25283ef0c0e33f45ee8251025a2abc5508c7108b608543d18c908c0f1934312879a8bff2f7410c8bc689ff015427f435389460fbc00184990c0200a43d987b10b3a1ebc2d181711a1a11cc2ff8d010c6e2cac583861d0cba198433b8d1b18ee2c9c10b872d17060d4c59245ff8932128c001860102e2343423983ef005219c458384a508be2f9401785ff0c2207cc02a836b06b213fc13145ff8ce2000c1f780290c022c1c22f859d0b4608b410c8c9918ee375442e854d1856346c2968b248ac70adc60344a7875216c43174499800632a424c84a7196218dc293c7b30f6201fa27fc115078d13467bc8305105d129e0018ca90946129465c8bcd025a05ca24cc4a3197111c68698ce4852f18dc208419d804a46120b8c7b30f5a434a03fc65b0c39014e80b8bb4800706742a7807f07de000c230817119622dec0298dcb1da223b4600405380a601fc0b88cb100062dec0ce854f07de118401485950b46145468284fd11462c3c44088871eae3af41898f711a12308c6238c7104361e2c648405380fe05c4658819d0a9e0fbc0018461005216543d685a30ed2099c28a8d0516221dec27e876d15c6324468482d900a630020b8c003033a153c1f787b10b3a1ebc2d181710ed21ddc3b88267170e347410f88f918f5099e320829682e3000c0b88233845e2daa0b8c07f033a153c00187b10f5a36dc0b886411b96067e16d8ed10e4d05c603f80030c9a36dc3128029033e18f40f6822f170e2d5c0b88182833f06742a785a30b2a145403f800307de11843268db70052067c1178b86833f13f4587822f0f16105c5c5411b845e2dfa001c19d0a9e01fc014802f000619046e582971e7a046c119819f045a2fca119c02900fe067401780031b9619042a782971e7a0d7c08d419f805201fc0ce802f0006372c320854f052e046c326876904cd046e3b48cb1180213fc0928f791846149c25386071bf5001629280051049000e0ce854f00fe16542d18515000632c4682811b0466308a08dc4fd0a9e0fbc2ce85a302ce149c2a28a2c800706742a785a30b2a1454017802906d60d843268623000632ec238819f185a126408d84cb843231ea24cc003093111c6014888d1d922344605849904e307b416c84710c7a0bec7004003800609c40ce80290c9a1ddc10c8c6109fa129a138c00304e10bde10c822d18b909c61198219182108ce01781251ef105ce10c8c6080a3149463e4003833a1ddc326854f0b46165428a807f005201640018051033e2244453817309fa140465e8bf50daa459417882f719da320430881ec82e7149c2ce83ef0a9e168c2a1802f00522cc458582330f4d01462ce83ef033a153c2d185950a2a000c2a180590eee00bc014836b06c2014408d8c2f182e149427e8b0b02e608ce03b802f0f5a1ebc26881210fe20cf40f7411b80b23de4182811b1f262d720b9c7ad16822cc437b84fd0a022bb416c8bf480a306742a785a30b2a1454001877700fe1e9c116859d07de153c2d185431942320429284ca800719340ce802910ba311c001819f0465000e3358ced05e2168c1f7859d033a153c623854510ba1ca43bb84b900521eb43d7888d11223b247ce8ebd04e201441af84fd1f82000c0b9435f845a3202138cc4710ba08ce1168c1482e7149c59a8563166605cc2d8915a833b09c41af840b06be09c40ce85ff1be61e246508231043a2e2c1198c7c86bf01fc138835f19dd140e3359180893308b464e427184e212620fdc7a3109d014e658862d0caa31c402986590b2a1eb43d785a3027e140c0c1851d11021b347ab860b1d8a198c2908d010ec20bc40fd86bf0d762cf43748b3e8cab1ec43d7866b060e1d7a305c7b10f5e1d743af8521060e3b1463845b588aa101224cc19d00fe0fbc01487b10b3a16543d785a319de32b467c864d0932145467b878b0b6a)) (q (ReplayFast.packedGroup 6 0x12e424d80c9016a03048b6803d0b3a168c01080270cc61534026d06703b1009e2ce83610cde14e40e081d88043000c8b686430f660dac3d8859d06c2168c7b5866b051615340318f1102f2080a00ecf0d0ad636c2001c00300423b1c17880670cda35f4013806b009a12e4014836106ce014c0888eeb080e119429b85350ad6308c18d801d180200e416c8def03dd008601380031afa08bc8ce4003800600846648053845e009a010c02700063294010804d00521ecc3d8863700a63334314847307a22214472806d048a1a7403f8cd080db000c652804d00a633342398027004200a431483d1110218dc3d987b11bfa1874330830718ca335410d82db1909009e026800306d60d6401386371afa2dbc6f3805304c6149c66884ff0235014e02684b90c020a5a013c003004e2dbc0018cc900da014a090cbd100aa0d0a08dc4a917a101b60018cc905de01340018ca50236333423984b90c0200a40cf885d19aa3364325876b051e33143d18a2680a708646324027809a12e4300802700da014c0b88b7e80a7014c08d87b32306343208dc04d097218040b8405380a632d431e86eb02e5014e0148649009a189408d81210cea236476486cf00b6014c027863d0dd6188a090c04d097218043b4826702421ddc0b88d1082431ecc2d3836d0b3a16546798cf70c7a1dac36f8cf88237016c017823280db009c02684b90c021ecc1b587b106c233f4658804f0c7a2ec4375861d08ea31c43328d01050e046a013c029004e0484017805b00da32c403b811917ba047c3408bb080db016c017806d197208cc0b987b10f66199430e8641231e32b465d862100b600a476382f106be3f7c7e68c17197a192c36a8529112901b6017826f033a1bac320805b005201b468c812d17ce1a0480b8bba80db067437586410b46165428a804d08e612e4300806d030633d2036c05b0052169c2ce85950b4604b403684fd17b21a0480b873680db1bac3208ec70cda101c138840b0eee01b458f42718b3a168c7ef85f2833b013423984b90c0200a43d987b10b2a168c13886650c3a190410c8c7b05f6067463642fb98f6016c2ca85a30886216c5f7851d16090a3e8b587771d9223647544271843231da137c05b0467110c03e4121804e013401487b30f622dec5c18b6b0c421994239861d0c822e1c09082331d52236446b8ec90eca45ac1e68b770d36183436886651d8e019c17884070a4214d439c8b8a84672dec327864b16c62e2c0338fcd1b6d04863b587770ef22e2c5bb879116cd009e026802716d611cc5bd86490c421adc34984b90c0200a41b583610f5a0d9c2d1847911062b4c5a78b2904de0a1c01a8db700c23f7c7e68089033e04f45c58b8705b2105c37b8ae8804f013425c8601005200bc02d81210c4209c42398883160e110c1378343004e2eb43208233177509be35b836b06c20a2c3648ad304de17fa138c05b0d6e0dac1b0827106860a2c364817284e31a4c1b5835904c62e8423b901c846708cc8b54027805e07cc1228621009a000c014802723162e843b9847711c2236c34e4027805e07cc122859d0b2a1ecc2d3836d0dbe1924310805b009a00a4239869d11ce238c78588d90d9e38947548bbd004e1dc42118b910886216a090c04d196211cc658804d0972180401485950b462c1c2218cef02421904682819d8a2a060e27e8b1c824300a402684b90c022c1c35b83610dd627446388685023709b4569404d8006067408d8693024201340c184711991060e31b8d7d16de115c6f3889f05f601ec668404d8242067408d8003005209c46528cc90c5218dc1478d95033e2fe466a818311020134183c6470cb619746688cd90d0e1b543fc428f800618dc3d987b10c3a09de642866104363192138c19d024235f40358db7042e0c1c63841218242067413b800304e20a3c177c22d19090a3e3d987af051d09c63d987af04e20a3e1a983d5170509c60cf811b0c42000c0148b6f19aa09c476488d90f8633143bb86750c9645a442e8cd884ef0674135806b0931067e3d887ad0c82372c0cf42339d921ddc46c88e080f700bc35b802906d616741b090fd186201ec6328bd1051e015c13b89510382036c5434121833a04841a982ef04650c1e2ce85a30cda3b1c0338fdf060e100c203843b0a8d0bbe0ce81210c92046c31086930052220c24c822f169e0c0c5c382ef1d92236433a84110ed21dac32a8b8a85df1924014818316ae07b417784fd082e2e2c10c8fe316c50bbe5bb843b05dd12663388db688f309a413686c916c509c60018ca502361a4c01485950b463cf466a818317f209c416c85150b6a3802090c003023600a43108ca511062e9410c822f18ca2dbc02c81211115046e001802902363294666863d08f2332424c8b6f005e07d415b822d04323214632885d1e7a0b6466c8cd5180e2fe224cc479045e332223cc63d0f661ec423c8b6f042e3194330861c88f3115c271868318ca08543d08c84823735f408d8cfd0c7a1bac638821708e30d4c5bd411b88221bac31e8eeb087e046a208c219045e2d8c1a9c43f024a43fa0cec7b30f5a18042388003198235f4670860b000633046be8ce106a633a40ce8ca90c4a00a42088c691d8e019c7ef82f1060e307467586d50c9611e4673867511ae1d9439c85210a523fb466e8443045e2dca23cc64b0daa) (q (ReplayFast.packedGroup 6 0x1eb459b833d06722ce45388afb15e60a541c29085218a2b5a013c021003a001466e800322da1ffc0148c8905b633a43bb876d004d00a63ba877d004f33ac32e8ce0800b00143b486051be500160018027005210cc0024029800612240b84005810a014c023805100061ffc0268dcb22da13ec014836b06b200142168db0800b0adc2798231043a2d5c5b78b63000a19ac5c54053800613ec029804700061ffc02682db22da190c03f80971afa1bac8c08b7a812f2dbc13b8cc880ff000c27d836b06b201fc023805100061ffc0268dcb22da0adc01484f3004e11246008b7b000a140c684404780a2000c3ff804d05b645b4014808516ce011c6488d7d0cba19842248277194245d440d84f30941021600184fb00a7112c04b8404808f000c3ff804d05b6190c5b38047190a1bac10f8c5c808f013400187ff05b62d9c028864300521ecc3d8804700a6328418984a1112613cc46f8db1043e122462e83cf1ed6238464c4053809a000c3ff82db00a645b2028c605009a000c3ff80510e2e37ca028c02100061ffc02682db191a206c225844916ee08c4677404d800613ec01080510c8607b42ca85a30a3236c42458489009901fe6d8848b0285014e335821918b9014600180270892112c6db402780060d6432184fb06d6021416b402180061ffc1ac83670236008422391468043009c00e802119c1009e08d80030ffe0d641b3844d0afa461a010c01d004e00846744027a312000a010c6710236000c3ff864306b20d9c37382e90a1a3d746db401d80061ffc1ac836700a6008400e8fbb0a1a046c174401d803a000c8b6802700a219ac17b407b87f2150a028c0510042000c3ff801d0ce2009c78d916d0b3a168c205917905ee19b42a18a3c80a3009c00e800322da044403d8027003a000c321805080f7043c290807f00f5014602886eb05ed044633382f6821f007420580278042014c00186430b2a168c79e802680ff014c00184391d3101ee2908053094612a466c8bd10a523c9460d40218b3a000c32180530a963d742d1916d004219ac2a1801d0f661ec47b5803d00fe2cbc03d8cf5045a326479e81ed1a321404604407b8b3a000c32180530a963d742d1916d004219ac2a1801d0f661ec47b5803d00fe128c03d84a9174a2f44087811912e101fe2ce85a30a8608b402884a3095232146628cd917a214a42688c1a80a3334468d852519e90086001801d0042190c029854b0432044463240218006190c0298f5d003a008410c8c6c8043000c321801d004201fc02881ed05ed00862ce80030c86014c2a58f5d0b4645b433185430042007203fc053003a14042658f3d05ed014610c8bee809f1b547ec8f770df90086597821900a2319200ec053003a000c8b686430b3a16542d1812100fe11442278cfd199233bc0278bb1021e060c79e81ed1a0a146460085010042067433186591a12150c292811912d90676638836b06c20a1c680826d15ad008666487b30f6200820c1c053000601fc22881211992190c3d987b11922085463880219ed6008203fc0530242000c8b6803d00520d841b3818300fe3324642865d0cc2336418c82f518c901fe03e80550cb201fa0c1c0031036014c09087ff0c8600f40f6807d00aa19640c18cc917ba12bc6804183881e1a0a090c003087242aa029c00300a604840c18915000645b46648661042e31920c1c22f0243000c0298643062a2dba029c3ef0972000c8b687ff0c8616542d180530cc20484231881b1b6e0b6c0134121800645b402986611b6e046e30181fa80db17b43f54053800645b403680530236196c8ce411b842e0442029cb7b0cb6014a088c4a318ed01b611786d0803b000c321801d00da0444090811b16dd04865bd86eb0da1046e00e806d02222dec368801d0222000c32187b30f623dac0294111800613ec349836b06b2098c08884ff0cb1044600184fb0d260dac1ac8263022213fc03f4111800613ec349836b06b2098c08d811119a1046e00184fb087243fc0608f0c82231a4c00184fb06d60d64131807b800601ec21c803d0952048203dc00309f63c3406090ff00f501b600184fb0d260dac1ac8263003a45b46be865b00da1144898885880ff129457f406d96de014e2518b82803b007403586930972000c8b6822f122a01b4231805280db196c3308413042e128c63240538006190c2d385950b463c3440d849b1b6e0c0c0f68fc8804f07b428c401d845e000c8b680270cce0074226919c809b0dac1ac8262804f000c00e8435089a08bc66480218946340200ec60300060d6440d850b0ffe0d9c2d3869309723c348a582e909f6165424d80c114ca00742bf833d03bd007634984b9000645b427d803d0b4e16742ca801d0936030405a80c90042206c8a5850b0ada16fc01380530cc60132029c003003a13ec2d385950d2612e424d80b50042206c01383590a161ffc1b3914b05d216fc2b680c90182153c1b5836100da1ca432a828700a501b6001803d0b3a01360269062804f000c8b687ff07fa14dc4188f108043000c27d801d0b4e165434984b9093602d4060854f22da00f42ce85a3089a10d42b78021004e01b4335805f0a9a419c07b406d86d60d84143866f0e52014e3d687af022225e44bd8975094e254a013c6630a9a419c4344021800600742b78435089a13ec2d385950d26) (ReplayFast.packedGroup 6 0xac140808885470ebc1c381d5039e17fc1b3800305ce1ecc1b587b10f5a1c843c0860708160a8c12e460786ce000c172813f05ce1ecc1b587ad1ffe181c1ac86ff1fb600ac0ae8c4100263e4a303c6e70f5a18064c18c13138917fe1b3800305ce1eb43d787150fd5034e06986ff229917ce7558464819b004400580cc8be31cec0d945b78b7602746a545b58d562a9a2cec2411a2915f638e8bcb206d15be0878ee107d1158e2e9826a8a9713bc0bb85468a6b0054009910e89eb1d543a7861c81b3176406c44a38bae16b440588b6885f08e4217447384723b74217c2851d2e140412e429786ee0a5c23c4425907a3a0c854441f907a3a0c7118e8d0f710c4e2db8147062509661828b5c84ab095412c836e804b00941e944158c2e0ce415486190c221d0a200c4fb1bc60b821b0c2eb09f628ba18dc06108010c6634486650c390c5e06d89ac84d716b42fa414b9c46052c283424d8d16023423742258806185c23742238446371c2528e5c8447128c2548dbe841b016c45e41738b62175c212402b8066366a003c0070056000c1168225186d046e489835680fb04cc7fc4071864a4212003c0070056000c0388b6704422d7a038c003044608ac61b40518c621aba003c05106d60d8400380710cc2300c04081190cb20a2a038c02b000e0d841b3807106321e1c341407180ae01c403e8fa303960202038c7ad0f5e3ebc7d187f103920202003c0070f3e45fa003c02b0b3a0d841b385a3000e1e1c038854b062e3bac2a2400780560d841b3831b000e1984676400789ea168c2ce85470056000c0408125000e08841068c5c80e31e1c29a40518056000c6278221192100ae13587b30f5a00ac028811b005605cc20a80710062014403c811f06b226e2038c563005605cc1268059044a01c220ac563005605cc20f824d00b601641068414883f00ac47a8172882b31c4632841518d109360188003189e000c10c902b186505ce01580510ac6000c12681730002313c2178b5e82e708940b9424d80a21ecc3d6811b0006107c1268c53045233f2126c41f000609341178c4e883f000c5af824d16fd0d6600183590ade314a1acc24d04962ed208dc63b0d5d0146001836b06b2097470b840a8057158c001802b189e014408d817384462dea08dc36b06b2000c12e8c4f0afa01c61068c7080a3158c0158cb119c2107c2b1802b196201c408d8cef0f6616543d685a30d5e3ffc83591971a0900ae01581730006089410c8c33207621745f58c5900a2046c6254173845e000c1128b5e805705cc0018c3b08e6092c5d085b516d600ac08f8f5a8b6b000c1148c3a88e7000c61d847304522daa239c36b06b2000c239825d02e615f601583670b4640ec02c8f5b1f5e04f405644738afa2a92217c42f154901c62b18071196211cc2bec11b22f511ce0018c3b196a09341b5835904be2a92038c5630afa16542d3849500e2000c1b5835904be158c6278ce1049a11cc550841f883e046c67740718b2a169c24a800306d60d6412f85b5084201c22dac003044a00042398aa104a22e5c117829d16be047c4b1457d8006314c1128cfc8adf09445cb45638f5a1ebc3d083c90fd9152e3d887af0cba1d7229ac7b10f5e35c2293c02d1ea50fa62608e74806f06bc28b8519006e18fc24283e88a4b0ed411c82a91bea30840cc808b0dfe005c6e990a48a1b0ecc7f4450b86c60d5417240b7815e441a055c0b7015514166a68d53082a353a281d115140d140631e8a9a89ff003c7d044e38a9e151c3d382d489c30d5c73e8da689a30c8c84e44cb8f2a22ba257c3771161129e2d987b7115a11e224cc0ef07763b72245c3bb1c2111e61bb808488a30eb42284477866e3c5223ac3af0d0911c605e825c84db175c1364451866e3102225cf551185111e4858221044a0834718443588ba10c63cc845e885b18a4441442987521afc06e8e6a884b202c3dd440b86d6102a211d12d00011076111820d044a351a20cc00304b9105e07783b6882705840d74411874a23f20fac1f504bd103e08b801a881b440c461440b8006097a202c38104a206921eac00306d60d6412f434387260d0a1e8c41d1aad0f3e45683c2879b12ec2fb4029844a00a21afc6b709690d4e73688c2868702f474b43158de61382189d08911561412183c0bf16950c0e43e908685f7172c05f81ae85ef0e5c0d742f583e60baa147c387051d0bbe388839105d10b6e15483b91de10b5e2e28516852f3a3c0d1428f85520cdc174427785520cdc1d6831684e30e84317426f91863a0c45b426d898a17da133cf350be10986091801a846708941068e3884630ebc7af421d9b2614b46bc41fb842a38d20f7c24b1b2107b66ce890e833f392c20d8431084e39320cec5e70b55060e20684191ab505c62128d60828710a46ec4121883e10346ae41119d422132087c0db0ff9025e08f845e810b0e841e1407f8dce04fc6094053812a3152028c64b084a18943b88260809b1a24346828a808f184430b86b0807b3c3406084fa80430894010402984423902010c2211c8900765a186731629001601e8003104e200a001c01d000a00846448003045a3382001c005003a000c0108c8922da198410a8c68804f17b43f84021804e008400e800519ba000c3ff864309f616542d182db03da33a428c8bfb1b6214045df832306b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7601583af184208e41c38e891bea01bc04a801d007a39e475881e9006a022435b8c7f014a030406480b5115e43bc0cc824f050229ec2eb81ac850316cc14085d711fa17dc1a4840c850316cc16888c30502458457a42d18bee0fa44a342819182230c73f9161152a2d544bf424f875e08e435b8bdb050a018c0e085d1035b06b40ebc5b31dad06b62fb88c3107a06b45a3916114f506b647e8349074a069452e4199898224d2052c01d014a034e2f68db31449029611c802b1bea01bc1d78e89007a39e401a80a5070e07a45cc8c21011231fc758801d0bda034c0e7811f022e048c05682850332018c0d687e5206e1f144848f8107da16442c7845f09c6160488f41ad932626a4525909b1491034e11c802b1bea01bc1d78e89007a39e401a80a503d230840448c7f0d6e3ac400e81ad035644cc4d48a4b14920eac2d888fc814b0ebc0e481c5035900f61d78387009e01bc12d82eb0f7a08e45cc863900563a2400e85ed1d5a00f46108089018e1ab430b9124807b045c12d82eb0c721ef4610868903ae1ab45ed80c903b10076037804f007a007412d8c74803b0ebc1c3803d0fce1f94037802b1bea3a2411c8b99184239e475890370f8a07a401a80a5115e0fb42c8858f0b9a02240d68f810392047c08b8123015a0a140cc806308be153400e855f0b02269c6ef403d8472034c73c81e9007a02943f48a42807b034c01e8a4300de08e473c8035075e00ac6fa838703aa074c3018605035a02d48778eb50332118a0d6cf7b019a3e4a01ec23901a639e40f4806f00560ebc6108035011231fc35b8e89070e3ac46fa804f049e3c3440d803d019202d48778eb514861fa40e686030b7e0a040d682d1152240f473e831685a3259c4be82d112e50c5e18b87fc835b2a5457a897f01b606b2140c02b075e08e40378c211cf200d404481e918fe1adc1408a4a85a3156488f4281839a0f04140891f118e40f448d884b021d0a0684d89a8849f0ebc1c38239173200ac6fa806f01a639e40f48c21006a02245218239075e07540e985fd0c0a093c1428f931ed617e4066424f81020a0c69f40d380de0ebc11c8387173200ac0278c2104b60bac31c824f018e1a8c0448bc11536034a127c04f00de096c1758639075e00ac74486ad0c2e1a2489241ad94a22374631872f168101be0158df504720ebc0d68f9305022e7430b8901070e097431e824f00de180c74481e7178a30845ed80e9009e0b440ec43eb8d561faa168cbbf035e17343564281875e0e1c11c825d035a079c0158e89178a37d47c980e91202093c0378c2117b611d434483ea849f079c31e83af106e11d4344865b178101be1d78387047209740f3802b1d1206b45e28df51f2603a41e3802b075e0e1c11c825d03ce30846fa81ad1f262f6c7448bc501d20b44480863d009e34fc5ce8ec70c2e19ac1278281223e118c3d380d711a61524215806f0ab228ea037ca8f1496447c46e897700de14141168af71a6510ae58b8a4b13423d9446e424f8fb61f8412786ac835b0e1c11c825d075e00ac480863d17323ad40d686890a022f0432d8d3e87d70e1c02789010472097431e860307d61ab43df81af03b10fae301824e8503181426c824f977e07620d6cf8700be11d2052d00f121211d2027c23900560e1c1d7804f17c6022c1b7404f80560ebc6108239070e069c0198089050239e40f482cf06de065402780c1014a24243f481d8814b0ebc11c82811cf20e1c01582cf06de207c0cc804f018206540d38a810149066603080670509029611c82811cf20e1c1d7802b059e0dbc40f8597009e16a424a8fd51d6a0b8c0f48033056e118c1f580a510c62dc45ba842b16f1029627983af04723ad40208d3f223e06b40318b8516b22d945b6877b0ac9013e1d78239050239e41c3802b059e0dbc40f8eb5007e0b8c649859f0b2e16940cc852503d200cc6108089034e0adc73484ab03aa048c142815d1d8e018c0278515014a15342b687d10fd5029676380a50afe403c22f40a58aee1e7c05281ad22e62dc2027c4f31d8e01042cf824f1e1a118c79c8409201e1da43c38595009e17cc250822b16e917ce1158b88809f322c64d8c9f0c4e013a2b2c6270ac9165666b8cc319062bdc60c4513833e3564090840b83063552140c239075e0a0435484ab050a18c4308802b0d2601046fa825b19da0d661ac840b045a08ac69d440b86b237e41178d3486b3088478b4281875e00ac349804104720e1c5cc80331842022412d868917823dac069c65b088d00ae1c383670f5a1ec41b587b30006001c17382e5050200ac205825d0c72069c069872116fa1e543c986ad091e17ca069c38706ce000c17283af06d600ac12e86ff05ce102c31c80070f661ec43d687af0e2e143c289815101121fac302861d0632196c22d402b85020e1c1b3800305ca04fc17386e70f660dac2d387b10f5a1ebc1d785ff0fd2074c0e686051ffe034c39081590a260544774802b06b229646098ab9129e2a1455890bb10762a8a069c7b306ce0e1c00182e70f5a17fc7ff860503a60b9409f86e70b4e165431f871f092a034c1ac86008bff0a041b3838700060b9c17287ad0f5e1fac70687150e2e17fc0a98003088e1ecc3d8861d040201dc6db45ff9d5636da151cbdb05150a061c3836700060b9c3d687af03aa0a8c38b87ea8057) (ReplayFast.packedGroup 6 0x1fca038c37300e12546527855d146d1dbe3b7895092132c845288a2b13d228dc262890892a3244c40b84ab21ae1ddc36a8627205e3c8a482cb2115962aec56389051589253e14c89d88def0a644e4426d9642253c1368a290dee27ba4a3cb21128e253e14c89ce928f09b448ac6fb139909b613688c305323a0c45b89d692172af44348aea921309bc2fb4905916e3afc13646f7864a1bdc28048f99f86401c28648f587f61172476c6f10dee28ca25ecadd097a2aea475c0130016058246ec01d11b9239e0c98239049e04d42ff48e588fe1362471cd89020a3702470c19317ee2f8c11d85fe91bf04e414248dd847241ea2ddc4eb0b75236e24880b31f51235e35386a10c39233e75282b4919b0de484190868abf230c46590830abd1ce67408ec30e71231e1be81a4917b1a4c62d4805900a22921a9c35307d122b62d885f71d7e1ea2438c83d1cf521164228da6846f08dc43848158bb2205406c47b18f623c7a455cad922b9229e73f84048ab7156c516489d818a0e3c15483392022402423b8bf717b602ca25ec4bd113a0d5a35dc8c30d75228e1eb857f226d227e02988b88853130421448958b6629e2443c5b1110e17da449ce9f11852246154880690230cdc408488d8d6e11d2443c8c11cfe043a442c451228201f2441c6a715c1220641588ae827304e443fc063031121f619e801c90d312ec41ac6bf224d0be61d587ab032239fc48982f9026120461c382a9100e218a3fbc3791c52210445844058b7a20ec48384050f1d16d611c85b48b77053c805459f8b760eac2cf87f71ca505be37880491d26304c487812b028a20440b785071e0e20d2431c847122e205c836872902ce1142203c669080d217627a87c890b320ec46089070a0e32fc2fb48558eb21142427c717051d101e2038ed900c21242425c7490e82187241bc33700390ac61588ae0905f13b45e947a5969a139c2f584910f4a151a413c393017a06ba412c5e920ce070240fc65d0cfa18ce31986310ce520661eb84cd12d6125a405c4910ee601840488bdb01f11e6e2e384e70f35200e3ca86728f3b139c2e3879d0e3a40dc0ab8b4b1c2e14723fcc24d0ce51fb616885cd1ea219ca3e4c5e709ce0efc8338b4d038243743d2c54d0ad6082a3cec5cd09ce1c740ab879b8ad614623ccc39b079d1e462778177029a3da2075c5d50965039e07580e68f0b0bec0ee44e38b62138c45d4783a07a12a43fe45e583020c7218bce83107a388c18b88528ad317942b4477d8e3a22ba294c529102d1de62de87788de705fc3ac90dc86271bcc18947378552331a029c3d70e6e1b9c541896b0d26014c7a4477b812a425a3bcc3a106f20a5c18b84a08eef0de484347758e620e8c0b5852e8edf0de41cf876e8ee717a479c4771870e3dba06ec0dd01b62a22127c1a721b20582119c233049d1db6385861c8ed72f6c0e047658df6272a301d0370e3a2eda2f9ce7f122617ca2c3c70f0ce6252430144298df6161c21447438df21cee76184c88e7316e413647378b86304c429813f121e345c79f473386560c9c4ee472b93ca0c9450546fb8752130435f88fc8df316bc13646eb8792007210dc7ff0e2e206a107c20f1aa208446fb420f841e086c69c42279bd6089c71746e98072228236fc3bd0d091b460778288857b0af476546cf84aa07ca366c5b10ac2175425f8eb311751b063a28b4c8d7716c41f4469d9caa3e7a2b4c4e70ad2151a34dc7030d1b171c76f8efc8d033b1c89c43118b921f12185c31106160dba103c017047e3dcc48282068ceb0abc8204673872e44aa338c00f00160622336c11d037e0762331c02f205519560cb80ad0115194e1d085d72179193e3738a2e805300a40004473876a08e414281fd0f5a0e5423980ad032e428a239c3950f5a0ed411c808b1e3e11ca326c331079d181e5df84f18d56181c45742ff86e60bfa213c3b91f71108619c84f084ab000c12a441b832a333a0c1c41b030504862138120828710840a1464b800620da0d6c5c50359152e0168f788a6b17a42a54477801e14d203ec3ad08ed00ce019807c85b70ce416d44878b92454a126c487049919263518ad08c5b0e14854462b8cd62eaa146c19305190bfe19282fe8c530df44664625871e41ba278c3b51fa10d961b284f08c470d6c89242fd86e60bf2310c339191d183e318862a8593000c164460d8bce3ccc2ce84f48c1722bc35580c9177e181e6e581288c0b3a1c79a8f9e8c07146c70b82d0879f0f3c2fa4601872a1aac74d45ff8f5a432a2fec3bd06dd11c61c984708ab3156484345f390321ff22e8c0950b3f16ec6a544c986fa13222cac6f50dda183a2b2c5550e790c5e37383168493063c43a8877026220f41248ece8abf204c23c455990ea39fc489842a8a0b0c94280c379159a1ee2181c37906620c0c45d44e39d7e4542255c5b11945128677683c288571ff480a903c881b17542fa426b8aba09aa1a4c5b10be90c5e09f85be861306f480c42f78a7215fa168c5cd05ed0a0637d8478849f37ac10c8e1e801300241848e06835b1c3c77e410d8b5a458a085c5e7216102961928eae80df0ed411c828b03260e4c1b782af056210bc027c0b10186005a01ec4bf12c900ae0858d1f1a5604346b9401d80560ebc1c382391842013c00e836501161bfc17282e90112207c6d28eb51bc9)) (q (ReplayFast.packedGroup 6 0x1e543d182e8837b1e043c582e88373000c69440ff81aa066c2f681dd0fe238543c885e90b9a0b448ab81530d4e1a8446b847d10960c242b9879f01fe14ec0de80fd03720ff402f866e861317348ab86a10d4e212c70a88d705a2054c38887ad0f2217a40c9835d209a0ff432f8bf71ee61e9c1848ef6833717b43f985ed03ba12ac0db80d50f220e4c36e85ed03ba066c2b984ab036e05f404984bc8373238416841439cb2050c1e88e48833717b406a81dd037206dc0cd46dd835e164c2d381e704ba0d8c888850a8b4f05f48338f731ded066e3c8817d09561fc40cd87f2895702c437b419b8b9a455c35086a71096385446b87110f5a064c168815317ee3dcc77b90192042197c3d340f98b6216bc51440d5833617b40ee81b101f2169c06a8ebb177e03244a783bb0dba04d4255476b93fa0c944f445a781aa2efc06480f90bda07742f4881d041a053c2d384030a9e15b423e84c10b06230c741894f15be2c048218b028e1b22dc51b44138b2213bc2094703916600b423046f98cee19e430e453b810200aa255c2390726064c37c447d87761daa112c5d51211035606a8026827b0e4c0c9817702fa06e40db9067061e3dcc0588d9e81ab254c2f681dd01aa17343d685e90326200c350896501aa153c2b984c30b06230c44b88030d260e4c2e6813d01f208940b081af012a11f459542258bda13641c985cd027a07740618973035e00ac0de88e704d904f62f680d50ada1fca06ac5ed03ba04f43f983930b9a06bc05880c320ce17a40d6879b12e20d74030822501aa07021aec54921aa1e043a4896c844b02c406190670b9a1eb42f4819307fa01840e0835b06ba08943c087f90a75089682684ab11ae19cc348870d0c3904f62f687f3027a17b40ee8393044a1e6c38183bb11cd1e6e2e687ad0bd2064c00a84ef0a6a16ac3c0846f0d4219ca381c5ed03ba17a409e8393044a09b40e0835d049d089686e8225109104f60d3813c8df717343d68393032617fc13282b50d4213b4486413d8bda07740bb817d027a25c44b981b709b200aa09ec5ed03ba06dc0dc817d02ee05fc2e687ad0bd20e4c0c984e7103a16ac7b985ff0dc20ad46ed85430c3219cc28a88e502791be620c836e8dbb08e45df8393049d09b647590cf12cd03e62f680f904da1fc2346c47f0055169e0c985ed03ba17a42e584e70a1e032440e8bbf029e100c13690dd0ee619a426587ee8a1f41a432444cb89ce1c0c425843387be41da201c17d036e419c1cccf7310ad09b65df80c903ba083413683990fe509c62f48270873322bc35585e909961e04138c5350a8e22cc62d426d977e077410688af0d5603240bb8ef90251083645787ad177e172c2f4819309ce207428785ab08da11ac8338edf1e8a0ff43b940f98bda07741cc80f90b5e16c41388a2881f309b440e85c70bda07742f48393032603e40bf817702fa06e40db90671ee602c477b85a70dc20dbc15a8ddb0c3217b4273868d0a861454201820d086600aa346c56b1ea612f626a802a873305dc0bf819304da20740be8f7303720e4c0db906701623bdc2d3836f056a18646ed85e90dc2171c27387f30ada13642a18515027b083401540f98bda07742f480f903820eec1cc826d09ce175c09e856d0a8e1ca434687cc827b09c413685ed03ba17a407c81c107760e642eb813d098212f42fb88c31d061bec56488bb159504f6273813d0a8e1ca4897868d923621cc37c891484e309b427385ed03ba17a41c989530ada21242a382258d4e1a84425413d8bae153c2fa88cb10261bec4ea90ad139103e62f681dd037a09b427385d70bd21f2c09e80f90ee61534138854f0e5212f42fa8c6f11862b2c74188bb0ada2b2207cc5c709ce0e4c0c9806101f202442d58003000e3e142b5878c827b20742e384e70bd20e4c0c9823901e603c45ed8edf056604f41b382af12c6184c30b82250ada1a343c08546844b064c2e384e706ce16ac76f875f0dba15343cd82248f9717b40ee826d0b8e139c2f481930f5a16ac048846f0d4220ac339426d84da16b42d78a208ecb05f40bb8f730c4d1bde0619066895713b485f854684db1d944a987690bda0774290826d077608e4255817f02fa234c7c9462782ee0e4c8338161016206bc2c98ef6895714844a987690eca09b42f681dd07760fa446089130bd207043e5800f01860bc611c83930326093c74b825d035e09542c882f10e9a177a178c54d120a151a136c3e911863a0c46089130bae1bdc4a383a1225e09b448587cf0ca20bc41bc87bb0956189c34386d510d91f2e2f681dd037a175c5ed823912ea1ca43a6874910ce1f2a4bac4ef0bd214d42a689058ae61a16775820b0d0909c62a682710a891d962f681dd09b224144ba85ed03ba17a448281c107760a843b249058bda254c0ee81b7037a0e4c48289790ce61a9c350884b0b9a1eb42f4819312c603f4867897100c2017c2a6854909da1e7c337861c920b06dc0de8393120a25e6006800b018603e447382d092c717a4078896317b5241648287810f2a14d45ed497582ee05f44b880c3005625ce061802d05a125c60b0801701620b424b6c8d70ce5259e7938160920b0e4c3ca87810f7a152429a806101f23e140588ef905a11bde214890484db09b437b46e589da1b92138c54f0e5209c24b2c01512c713bc48649538bda) (ReplayFast.packedGroup 6 0x3d401542cd8e9a0b34162825d030205e402744cb838a0062052c9fd146e02944cc447f870a11fa264c0e300c111fe48b915f12350bbe388847f05dd12ae22d803108c5123649e894088ff41c47a544378bce1a843538c7f09ea3cca1f8c18102f206321aec7d106b90f9e38f843287bb139c2a180651f7d0f4e2c4826a87331724739435d8c9213d21a0cae10c1907b672f855d03d901fe7d8807f20190cfe391812885ff15b43a484ca85e32bbc59f908914fd0b2e01a8f7a857b2c2453484c915cd09c6138896e857724fc844895684e3250c4ac90b512fd08360cb8f46841713b431a41e5891a16aa00cc01921e5066e0f58644831b0e6405a8016827b063449841038f5e08e42fe40d5873e42b2058cd4f042e38b200cc01912690246131812900723dca01bc6110c2a184c15a8f4e803303542f680370032042c2b687450bce139c2a1806503261ebc2e385ab103a0e4c3eb8091029e3b7c7b9804f08da1e34131409187261cac0d740618bb2438a00cc03701aa1f5c2f681dd0122035401b87450bce0e4c5a6801900c212ac0be8e1b0a8616440d781b70bda136c09e40618162152200cc0d5006e1d140488535169a0efc2f387af0726064c2f68061095605fc17882bb05962efc0d784c10b2606dc2d380191b620f7421b81030f4e066c3938ddb1e9a20e20cdce1506322512081c193067e199470a8319115500663a28b4d0cca14f40bf84090a6a0efc3b485e70f5e00643d08793088a09c4369819b041608340818d8d1b1e361c6ba8d7680330064204824508ca00bc000868102521a247f886ad0472187c30a863906de0ad415b81e510a23c2c17f83d3057a37444688e62857b13f415e42ff9c66084c72842bd9cca393c15e8dce8597035401b8745169a179c04883bf0bda018415d866505e205f425585350f5e0e4c0c982ff06820fc4459803b11ee1e9c165915c86831d1429a8b4d077e1ebc1a08679088a09c430d8e150d5a1ba4094434188ca00b47b9816120320dbc16987a685ff17b406a80370122018417884ab0e8a14d420181b7005a00aa15dc17f095614d41c981930a8640842c881af036e169c0a982ba85e305fc25587450a6a2d341df85e70f5e0e4c0c984d90b962efc20180c5057614f4332850f0b561b2c23f8a9c8577435438182b509ed01863a28535169a0efc2f383930e66151c2a4849109da19941fd804f035e018426c851f04e200ec23e835c84e3119433c86f9063209b611e826280c30e4c39981af0a8e13b42a480610c6a09c2048c5ed03ba17b401b857309b602440db8081095600aa106cd671aae35a46ba8d308417353c0818d82833736646e28db9057636f209ec5270055024601b857301aa1d142f6809103ba02c65a6820b0921024601b857301aa02c406480c307ce17b42b984d5223a07742f387450a9a13bc2b9879f1efe11f404840b18bce1d142a684ef0b4216442b987af0726064c2f681af03ba0efc3cf849109b6066c2608f3b0162024c0a1813d05e209b209ec15308fa2572058cb6101e602460a1895c806f17b40ee80d50f9e14e410681930f5e179c2e684e70b561e7440e83930bda136426086270a9e1bcc37b8341012202c425581a70f921dcc28b80370e5210e447b8d4f1c8228244fb89e3043e0bfa048c6f3077e08340c987af0bce173427385ab0f3a20741c982d11b06053c048880b104a36e409e823b0206150c2ff8d4f093e3dfc21c85148c4f03543e78539041a13042f684d90f5e179c273879d103a160c462880d0c4e02c40d3828d0f921fb464b87290dce1bdc3bf8a468c4f08340c987af0bce173427385ab0f3a20741c982d101220edc37b83411b0638fc6dc856b02063dfc6a74091877e179c0db80910d1e1e942378c97206a312229cc5ed03ba03541df87cf0dba220c2e685e70f5e064c29c82390b6a259431345398a7220ac825453981aa0efc3e786dd110617342f387af032614e44b2886d0472189e3b28491076e189c255800d05a200e437d476581e61d943cd48838d4236a43394765877e0e4c473453981922efc2da88af04da1c946d48491076e1b2c3b286f706822d344b9853918ad1b762f686dd03b91fe663f80888dbb03543e7886d0f22179c36e80c3095611f236ec39303260efc11c8b990f5e106c2e682d10ff21b744418b4c90db2824433c29913a51a3e34790d08ff31d3c3aa88d71ce61b7462446f78ff21bdc4f5482b853240cc2ae8ad68ff31bdc3fc4803830205e400b47f993f20cc44ed47ef825a18ea3e7c5ed0fe91f2e25485f681ab035449a479b809e0b4239bc3a1118230d4465423786721cda043c273010e08da3a9c4bb125d1cce2c88bc28e5712ac0ee453b8a7624c237bc7330e551b761b189268c770aa419046358d52336a1ccc399002d14ee2ae893689ef312437c44bd8eb61d4c30e43d191421ffc23041ab84ca1fca030cbbf029a03141c9819300c206ac7b98b9881ab17b406a87f281ff1aa41ec8c5a81ab03fc06a85ed0fe2099638888ae835703145df80c90b960e4c0c9806117ee3dcc23681b904ca1aa4351861d07f2001c26d819b892e13dc24d40ff8bda1fcc2f681dd01aa1e4407f80b10186005c0cd81a703561fc470a871122ae1a9c35088d704b6212c1fe82eb0f4615221aec3ed1b6218d431d8b8081ff17b407f87f28613))) (q (q (ReplayFast.packedGroup 6 0x334c187802f192e011401441058bd207046eb8f79005e00041108db9020a360a185ce0b067d081628f83c705d5042600c83c900ce17b4015820b005617b42608109016208b418590950cc2403c06682050c2618cc36587eb07a3179c64b430f9bae1f047bc408f836e023a12fc3c908be1ffc1ac40f59b42183c33e407984be13042f6806700f203ec2f480191e0a0c3c1e480810161023e07a838911aa340c02e8771011e3e3c7b1430f8d92365c8314079810201e2126c0dd1b8608b46dc40798bda136c187400d8bd201e42d5800d006a0934657846e861f006403384c107920424341822d061504266dc81091a9d0c2e6b281091b850bfe46b87ea8227160c416811285e71d6c18e42cb89da1d7a15ec5e707d63132061c0dd018509b613686ca8567015c02d8f388067139c019830f0a36058c2a140798bd201e42d5425f8bda136a12dc143118607960f2883d05790796741883d0a0e0792129c5e70eb215342288412844f36c422d420b818e082a10ac6e10b12150a061c0c31b71083e0bc8674841702d406482fe83cb296c53341619d6e0b2c12f4121802a003c8678824816302c4115816081ef03dc1078226811b28c452489e3216a264a033c06700321f7c2f687e50242153c2b685730f461e7c046887d075e453c655808109b613040f28685042a0d6440d814283cb0edc009408d80ce04848a7806700321f94090856d0f3e1e8c2b9854f0fbe17b41d881e509b6130404083f1098634fc1ac81070d921ffc04641f59326195c524408d8286085203cc5e9038205f403c8825011a00aa090c0670bda04840ec418d84720e247b18eb6824300640c683af10fa08e409087df071217a412981e5036e082c0638bdb09de14d415988790e922ebc31a8ea303e9082e11c83891d6e0244351884b0a92151c1fc820a84a717a40ca8019031a0ebc43e87df07123e1c11883b70382199c0bb8ea509aa1b1a0c6c18d01f60634771885f031a3b8c00c87df01fa019c09083b10bda079432483c90986094c3c384390df1094e69f83590d92041c1e841e580ce00643f287df07f9063603385ed03b217b400c838900ce0c2c65987df01fa0794324818d024217a41d883c9038205f480b83c702521aa442584470f2619dc24f41e5831a048400c80670bda13640ec87e5071217a41d883c9038205f47bc9017078e00c417981290cf218e422d85410f4d063600c82530242019c2f6830b07e2076465987df01fa19241c481950bd20ec41e481c102ee05f40c683db018e096c0f281e703d634fc27b851683cb0974094836b0d1a079212dc4ed0a7a1be42304253803217b426c83c5079200ac3ef80fd0242019c18581d9196613f4129825b006a209404686911a7e427c70a86f889fb130421143fd944a292c4c9873914910c2e1db81d8858b16942c44121803204841d7887d000e019c1c485ed058a21f411c87df071208c4655849d0616004a0a4c8471cfe20f474188c111f504862f684db0102048403385ed07fa130c2608148898706dc0ec4149898632cc3648148898734fc21187870c6e310c2a443fd87920062090c01900ce17b404083fd0102006403385ed09ba130c01583c903b203341db8cb31a7e108c77f8f0d1a8243ac0908a1889ab0ad47de42c5847232ac0ec85e9036e1a1416244cb875e08e41c48eb701220134356449f8252097431a83630dc912760ec83c51de510e627681d9036e3e6a208c1971df50ff626d83f18056031c05a82ff83b20f1441242f39c1e04a2166c5ed22b10b162a281490b11019e00c87e500cd086669382191a4108564ef8a1f143a128c5094161842a350a07bc20f1a89004e1d783891f0e08c40098ea51d463ef47b54013875e08e47c98f870026233a061c0dd13ee0bcc6da406780321f7c2f6806710fa385419e80fd018607140648bbf018a192407d814d17c6063461f884b0c3a058426d80f7005505861fe85730df2450c2a440f787fa015c02c85490f3e19ba061c067003221f43ef81c50a4d024e37c84628123098c31e825c80cf00641c480f701922efc03382391d6e097401c8f4280cf006407b83c9078a2efc0e283890bda03ec04880930ada20740a783f1031a0b14033814881271d3407d8bbf019223ac0498161007200b401d82cd0186136c26a86c908c105860b083f12165024607b80190fbe03f432481c501f60f241e28bbf0b9603240c983890bda02442b6881d029e0bfc0c683dd0b36127435484fd0056136c2448fb107f61e4c23040918bda03ec475809301221042049c5730126136c015409191d600641c487870e921d047c486350122003c03b8d3e882323ac77280fb0bda41342a488b50822136c21e843f1a7d104624b849b005600ec21c9000844b1ec431a40f7803214e41d782390996064c3ef8389079208942b685c7103a10443d8849f01ee3e1c118806f1d461ecc7b5449f83fa060416244118982127c35b841114960eac07c88fc88232a4c5458410893f0ebc11c819307123f9c12e8263035e228412a849f206a1e9a112c4c100321f7c59082250db226a207bc23901ee3dd40068abf04b916262d186e306dd104620889f68a73006426587df0a4f274c260852701f22052293c4291525145e21e854289fb004c02b805b0a9213de42585df18911356364879f0cc2300c0a440c38186) (ReplayFast.packedGroup 6 0x16cc41a4203936221344c241f7824228244e985af10d2292a090c121144907d61ba88b0824316bc2ea83cd1182226c0c688cb102604843eb81e7941227dc52384af1325079643088a4831b17a464b83b70d6e0632090c1c3024100660e18018833b099c1ab418d81ae00da0b0c9c31c3a26d20a1c5d5115904b670a87150c3904860068d6f001a28240c28d8480732fdc168403583ee00e401a82d08227162404741078ad63efa07fc17f0eb21e92033c067126d01e6741807881eb00bc07a40fb99fe081207ac02d0a16342a066ce370001032601883ec80f33d04438405f87f219dc02f406f918239fc6d34067a0ba256a02fc7490cdd0036006893480bb0f545a8404f85961522022c1050cf900de2ea8f18806708f45f440138bce1f442a6400d8026006402285ed00ce00341e4801d0472430c3f540138bda00640338045001a004c021823907120ebc3d8804f03b20f243f584d909821eb42e6805d00be1ef446b81ff006611d4347865b0a62390c01b405f803217b411c8389075e1ec402781d90fd60f2446e867280bb08c40fe806e809f0f240e283b702fe017417f803383fe0bca009c04500320f2400e803300263e1c1d782391fce437c0c64037964e2d1454785af0add004e019804500320f2400e8043001a019c2f6804f00263c8446740138032011400683c900860074009403380320e24022804304720ebc1e4801d0b12003403385ed0bd207140198f8701e2013c1b3805d006e1faa02ec2390712058201bc7bf0d422432019c019038a17a41c48045008608e41d783c9003a162400680670bda00cc347804f06ce16ac3f58ea50f7e00da027c3af047217fc3f54033803217a40228043075e0f2400e800d046207043338177119e0ebc1c48fbd0d8d003600c80450bda179c006804f192e1d6436283af04720e241e48cab00661ec40ec8635154d013e00680190f5e01141d78239071217b41e4801d009e076454e8bbf01921044127882304b9013e00c83890bda32ac0228239075e0f2400e85890bce31e402781b7175e179c3e882830a9a151c3428443088234fa027c3af047207040be8f92801b00642f38045075e08e41c485ed0086040c0068c970eb21ec41578ae101220f2401981d9009e07f42f24033876e05fc141831c801f0174773400d80320e24022804302061f6c2f387af075e08e42f683c9003a162400681d9001e3c8415a85df0c2a186c28686ad051a3ada007cf87051a132a006c019071201140218239075e0f2400e8589020613042f684d90fb6019c0e2800d006603cc07881b7001e15ac2e7808f08de186c3458037856a42e475b400f8712010c11c83af003a162408187db0bce151c3a787d10bbe11d40078f7b11e60c2c3258036806708e40e28389075e00742c481030bce3e1c26581c11b5a05dc0478ddb0b9e15ac01980379c86291a006c0190fb60714536804504720e2402183af079200742c48103098217b426c85e700ce00340798685036e1514831854f0fa2177c2c18475001e230c7bd8f7f1d6e23cc419864b02860794508809d1315003600c87db038a29b4022823918f20e2402183af079200742c484c10bda13642f387af00ce3e1c11884cb03823bac04a800d019a05dc10a85cf0a12404c01b854f0cf6096c2c140438082010c349882080b707f411840458bda32ac00c804500f2019c26c805b09ce40347d885c31b96017c04787eb0f5a13c42d5820b034e19b2047c7af0339017e26c88e5090204a202dc0450bda136400c807900ce016c3f5805f01f60764105860680bf136445786ab0f5a0f141e48121011e0edc0bf8ee31a2603d474a805f020e0d6410390c281eb0c747da8d3e811f0f1409084d919560f2407a808f1a2640fc69f845312d23ed42a440f5838a0f2424e820b02fa100c1878129040607ac69f81e70e4a19f202dc0450bda136400c83c900f2019c1c485e7022603ec0ec820b177e03d43ac8c9700b6199c32d831d0a9634fa07ac5e7078a0f2407a88f9025a115421f80fe825b089c2f380ff196610f469f40f59dca152c5c988eb01ea34fa089c0190fb6179c02285ed09b20f141e4807900ce07140898d1303ea40fc0968c9683eb29cc2f38d3f1b4219f431b83e903ea230a089c1c50bce0f141e4849d04160edc0be81a9044234fc6d08112849b368433e863701ed089e2298d3e8443115c1e3844681ff15242a280ff06b907ee27382d6808b011400c80fb1a260ec403c83c91e0a07ec0cc80b083f70f243648e95020e097a089c67d021318c484c410587f219742a440c38b1e14ca035c1fb1c7d016e7f8826c808b06642f68cab021200641e283c900f2019c1c4810503b201142e58bbf04163d9c2a582bd00b6030c4718549056601ac39490e71fee2542061c56b089e116486d82e1044e00a2035c5490a8a0d742d083d90d52442a022c5ed00320f241e28109020a0764035807900ce011404a8dd71116016c089854f018608843f540c380d6044c2a780c28227037408940c380b601642a48759018501161e483c5020a076402287eb05a2147c2a5805b04421164126422797c60952110c549103e0932022c10507120114110856b0886116401483c7005e016412980c28443179c11084451b42151479c867d0b22183c86d81ae844300a41e3805b0566089a022c5e71ef2)) (q (ReplayFast.packedGroup 6 0xf161c682390832106a1b6c80d17e102a634980a8857b114403e84ff00c63e547f241e98c420db40f4423184620f0a00cc019144905be74989071cfe41b40b787fc815b112c2c14089937624bc828898c803302b400c8089053e24d2044c019001a02242ea82bd118620f41b381c5141102b61e28019803202241dd80ef076e070c779817d015907d60e48a08815b02b42ea8403057902b611c8f92815706541db817f01430a3413c8276811326a404485ed03ba022405087db0b5e0c2c2ec85f711863a0c00681ea811302841fe80d3003202240568413082a02ac3eb85af0bb217dc46588131412291c4e081f513ed02ae2e6839703260ef42f387af0eb20f447d586c3047e09ec4b2863b030202ac01c441581a60ff405687d70b5e17642fb88cb102628241cf8a47215a278a209c5af0bb217dc201c8c3107a0d9a056c5af0bb2100a044c5af0142034c2ec85f71186225c1fe80190bda104c3eb80ad0112076a209c01901420ff42f687f517921b0c08981da87fb034c2ec83fd0fb616bc201c5f711863a0c0f543fd8fb6176400c80d3039e104c37585af0bb217dc461883d07120ff44fd899713ce0e8c463840300c1104e2d780d30bee230c41e88c111360e2400c83d1106e1adc1fe899713ce11a425a88c70807035c04a84ca87fb3a7c4c943e9938621344ca40a18bda0fa40ee8a4b07d202841ad43f1864642744da435b938209fe14d8a0882d31cdc4fb40a184fe230448988170e5240f435b8e7f0ffa035c83681671196204c1f480190bda08e44fa8edd06b60d444a980a107fa0fc405e81551d2e05a446b84d307f215cc2a443fd89da1c021f8c993141227dc8178478814309fc4608e7f0ffa035c00c8913207a1adc76e835113ea205c836804911863a0c2d78521014202f474b869307d7292486b8a0887d3292c1f485af0ade24d21f4ca4b04fe230400c88c3107a0ebc85d8239039e0d9e4e0884d132509fe2ec85af01a617da0b4ce7f122642ec215827f024e198c2b983668143230473f906d11863a0c41e86510b5e0fa44c48a0d13d605a405043e99196204c4618e8311821dbc4fd899706ee1cda1e6ce7111810d9e4898e7f20da10ac0b38c66858b0ed47b741f18a3e285a089c393017a3a5c1b386ac81130e5c2e683bd0bce1ebc0c98239017a3a5c04481030d4205541b38113058a0b4434987bd09ea119c23788e71b9211ec799801101d218641e58ee5050a33b44b5801303e2049a1b3c393047202f40484155847211c20a7c155029e03a4076801686870ed40c98393047202f41a187b101223ab21acc1fd1dbd06be39f81b908e106361da85c71cfe244c85d842b06aa08fc0fe8edf031a06ba12bc33904ad07a619c823a81130e541de823918420d642cb804101161a4c05c8e790f8a02240f4870915c10d661de8239086e240473c80b903d21fe2056c3b504720f443fa86c5072a11cc076865502061ec415780ac840721941634121870a16bc42c40198242273400c800d024224bc14989ba803304844e68203024200641ac85b116521f6c5954359824200641ac81c913450d661d380d30991080e0908019139a080c2d984e1134607144c6420387521afc06988fc82871afc25f88fc8243034c1018359079a050c04f89d70b5e04820a1c3cd06b2050c101801906ce25521e6c359028600344d843598032080c0a1835905260f1600689c08763270c2ae89bc86b30d6449c8367822222b42ec8921038a247a1acc00d1245050e0a18019039226a20a1c14313a508f638f81591ff907ae4e087a9149102b605688d704c604a411e8f7303d6187219fca61109a2a7a17fc15102b2005a101c0d30405082e82989c684070cfc17f835900320bfc00685af038a082c2eb82030bed082e1058ada8407230c41e88c11226080c1ab820a86bb27646d389ae867f0bfc19f835986b223042ea82bc86b3244c73f89d31b4e0d5c4d7433f83920062187cfa714361574509430b898a24d217fc7db00310bce260897685bf170c40c42d78722180a165c63d0d9d0af62d783cc856b0f241ac4037897600da01ec4c100790ace260875283730b7c0dc42a38aa2158a146c3ad0ee104560068a3a80ab015408a426d876a1052021c101008509261c0824884cf0e14212425f86ee128212dc39f0be1094e1dd82a284770e342924231873627da113c4af130108862d88379079d083e2d98377079d006606980188143214c36a80998a0e1e3c05080990d2a1a5c402418d841e02aa00cca2513a6063400c85af01c6439200cc0191351085611d823d08dd081e1c6834500f106364e58019031907960c983b90eb2179c64b87af05523eac0a9814d22ba3dcc33381810c750636500899f028716bc097c3a70991048645687a90d32162c44c4019944a0064090812f1362050c4eb412f80322824090812f05220a640e18922803328240908019025f063429082950b5e26144ec89d7031e175423487ab224e409c1e686b90d7a2304461858d107a3a0c36b85fb21ae328c097869709f207920c6c18d03ee26c44c2811113ad07de14889c0831b16bc2ea83cd1182230c465889b102606344e989f700e2264c4f1838d073a0ddc1e18a49064601e2090c1211412081c00c81c303ee273451582910852252a105c93b0526271a103c121141207dc4e6898d1456) (q (ReplayFast.packedGroup 6 0x164c53b44198152274c2ff8fd71352113c51d80bd169610643078da7108e3a0c5248a310ace291a307c0bd16960e9c57e904b09e3038c8504419871e006417d80bd09e1023620c88628093012404681a28c0f0c1c0ee45ff89ae02a64e980a913c5101e2038f091699179646182a281530a540fa80a88b7f16842ff45078a0e1e3c04a88bc83db29245238993146213040f640a98b7e17943ed83c9015207141c38199022a29242e985b10bee230c03cc079132517fe2e188a30a3902a60e280a90baa1f6c07c81990bfb17dc0d4c8c3107a0d9a054c1c50fbe1f6c1e489350c1e02a40d483b70bfd0a4e4038982815317f422981990526183c05485ff947617542ab85f2815316c42f587af032a17b478784e708d617fc3aa84f50e3e0f9c7d8854f09b6160c0548606852717f430786270526260a313c1ed052626f2307c2931385181e3d78f0f0e9e13d423682130e3e3e5c06545ff969a17ac1df85ff0c0734fc2238b61078d17fe6d090248bfb0a4c4e2436786ce28922f9c99320ae27022f2c29514110a962ab82a48b7f16fc14a85e48be306dc41845e5941207144c945bf8b7e0a540fa452388d2419429184b08bbf27e472f89f086c33a0c41e83850a0e388c3dd8095027e1a4c1b045d18bb627aa2dfc5b30b7e24ec1d485c78d7e066447e45bf8852292a2dcc551146d16de2a7889e8b4f0f841ef885c8b4b1b2c3328542827720c40a8813b1f91168e461840c8b3f16cc2064597897e44f22c9c5571321162e42689be89071724241458980fe2942241c71d206e139c2418ecc8ac71334029454b9c3640822a0c17510610ede1df83b707a21d640bf87ee89d71c5c275815106123f2229ec5c30c5914e629d879d15850a96396862e84330a9462f42178432085c1178d808a6715dc114c3d71e9211ac1708fff05bd087e3498c2884270b8478e83df1f6508461088d3d1c4e087c6f842118422084c1148d48842338ec1088d6c8a5f01d403980168a4f04cc7b64255872a1c7481b82e70d26010412a45259d462eba28fc0e920c1145e19b82a9223619f4807865d00f914265dc8dcd15c113f627e90ee8a031c747d844fd8b921c740ac83e112c10e662e4913307321c6c36290fa89df0ce427744f9a2ae1fca26fc3bd0e36137a269c5eb0d3e1a9426990fb15c21ef444444f785c2126c1f0846d002d13be38882a920e90d06277869f0d4a0d0427a8709105d13be2e4913306d20e6438d86c50c1910ce38c843289bf1c2426a8ae11e2a16740ff905e89ab1f442ce8ad489a71a7c3528ad489971a941cc44c98b1e0702073c63d01cd00d61cb85cd206200d2250c363093f0ab4756449d8f7a3cb2240c3b92199103e11c83bd072a11cc08b80ed081e3a5c04887b111ae2b840ff86de88f70cc487044758de20dfc34e4471930205ac4c344558e6a27e2229c3850706260a227c1f7141111164c387351321107e1c2841e87ff0ca44fc431b86360ffa21ed0c1215d010e0218a428533237c2ff404380861f9c14c835a87370a6c4e042998736010c50489d3053224d422287d908171384525439b83d2010c3ec81d103961f8c5048a4b132626a4523833508f221d448989f5102e1cbc4fb432b868e0b141a2431b8636079a181cd5f033e102a11dc9891406051c4ee41e78cca3bac14441cd88ca197c22e412b87f21182051c8671249010e5218a25008604ac0e68a48813f028c04f809d130507364e0811103a6264a051c91f0146248a095ca2503aa29240e9893513263a0441d8e7f0256052e0e689a8825724d43f08a4b21362e544e940439492290c0218a24811b04ac0a54043811a282402181e70476111212fc6f10662097a11dc04306561f740e88295073e16e43d78a4713260c0c4f18df50476022c19185d083cf02345048043088a010c19585b903cd0cae4e08111040f07444c941e783a2264c3ee8a4703ce0c0c43b820713c5010e0218a24838f064c1c9810280871ebc49a829f13820cac4fb83b90fba291c02189a910ce06540e38df51326278c8498c7280870a7c4e085b90606278c15480431d12219a195c32b13520e6c0e3843d13250cae19587dd148d0cae1cd85b906f20cac4588e910a0221d451886e70de239fc4f18a97147616fc2db8157132502360468a4303a207a649a82a114110236525808d144a282452181e908970a8449a41e983d211160e589a883d329244c981111382282422281e913c50a5614a89d2888b11144e9844b0be621d2225c3a1123a40f44668847184911164fa8875065e1dda0f4c1e909c2274a0f4c9f510ea07a43bb8335148d11060b38568811b2894525808d141224d44c989f7074210f619485b6811b02340e58a42811b28944d4808d08710fd61fa8a50887326a41f58a4a87eb318c4fd43eb93ee318c51d408d811a27dc5248a4b0b7228244c983790222167c2708c39138202544e98c5107d5023652589f71492290c504899313c60234192877887e70fcc1fa8804886f1714215c71d20e910961d187310a5d06e605381b888330ce44484415a18e2d2a1e5c3bf11be124210ac4df0b56085413186930f7a0f2c7f74413877e06543d78239184203bc6fa849110fe0a12201c01914750f2e1e5851c81330fd41f9809887fb0aa40ab82d7169504be25d812e81cf0aa438e82ed02b205447d480e70921) (ReplayFast.packedGroup 6 0xfbc0b184b701d61adc233859d041a125c82f8f9717b5120e71f822d1cc111660ca85e9056e017c1858115087e13c407880f305fe17b422c858085ff1eb417f848282a3054400b4459856e017c1858115087e13c407987ad015606641e4850108b2423c058450180520f1c27d8d3f1d8e117a278c7ad056e017c1dd8ef302fa02ac2f683c909e2140415b805f01021a0c7c98363086e0c3c88f45019de617243d685e9032a14c42c0846d0906056441244f187920adc02f83bb1de605f43d680ab0fb60e1c0e284f10a721402278c3bb1de605f42e487ad032a14dc298846d104a0f6c7c9853906c607c422f443f8bda136c21f830b056e017c1dd8ef302fa1eb405587db09e214e67e78f29051113c608a830b070e071415b805f0f5a02ac21f83c909e20eec779817d0a0314042e48f9306c6090483a81f120e6417c1ed812a89e30c2c0e2811509e110fe2f684db0a020c2c3d687db022a14e41c381c5056e017c2a280ab079210fa2a2c53b0762414c121443f8bd20adc02f80f30bda136c0788da30a8a447c0f8843f078e0ab42a48ed3088d15160828f01009f013c2a24539838a13c62a789350baa17ca242c0ef077614fc368842f850a3a9475186650ec510ae07783bb032a08e41c6849901822e642174407809a3ffa202c239071a23ba185c5ed06161fd21fecbdf05090c2e1858a3a87eb172489983690e361c2482f8ae107e900c6018849687eb2d3433586d080cb0194203430b856e017c2f6801906821fca132c23f10ad090e87b89948417139c52241e592f6082c53d40d987761e440628bdb01662092037c6150c221d9a02fc0a913a6017c202806f0fbe03643f281e5039e0e1c4d48a49149602344c941e58ba6073c0eb824313520fd40f289930a9e155413285630766048473f8301952e27da132ca1f18c627b2121c2430aa207944d440d98fbe0cf42e987e5135203641d682a9061620ec46082a31462213c180813f03ae17dc2db8e23132503664d485d301b20fd473f85b1118209560cc85f680df101402f89d301520994037825486bb075c2d242558bda1fac19b82a9070e14841ae871d206e0a3c173863d110a095421586b1008e186c3ae4255866e0aa41d6825486bb14841d6833707fa073c4d482d506ba2304212c2a30e7a263a1aec33705520eb473f8c5f06b90ff615489a90616230415184251462264c1fe8538861739fc62f8aab1275037606e8dec80df101402f85d30a42274c05487db061626a40eb806f08e33c0c2fa430b839e0c2a0f5c1eb14490c2e29c830b1351113e2fa85830b6216da185c8c11cfe2aac49a42658152274c02f840504ca0c2a121c24313490c2e18581cf1352264c2d981e50aae27e46318a4e83cb0e9c0f2430b8ba626a406c8e7f11820a8c121842513260c2c1d98a65089e14e2185c5af061617da212c5211e061cf2132c593080a017c29089d301521f6c21280f913520e9c23884f3039e09940b58f03209111c60e78470884b101402f89d30152073c4d483a708e213cc1328a9702d639fc46084f10b4a16142d885ef084a2932132c9f913f6261c2ab85b104c911c629082d5090a29cc82488c308e205ac74185df13f516de260893885e703e4278915105e5164e202805f13a602a43ed85928b4b13c425c85d30a4245442fa8a4d0b6e26522c9c9a901b239fc4608539833213c62e98e870bee16c452644858546174c29082d50bea16c451a40d9952e0364494442b866e0aa42e1842a889f03140ab83870e3a121c1e482f4883327ac6318a0e882b0e3c3c2440581c6017c4e980a90bda10140ed440b933e2a5c4f544058bda10544d483a7146216b42a884f0876727bc6318a2a84b316b42a881e4848727c46318a3683cb41240b589f681c7113c4e9405f80be28ea036d0551099017e02f832900da274c2058019039e0794060808b01c6090c2d885e700320e9c850854f0766139c2e1850f04b10ece2ec83a7036a264c0a48a3084b3139c2f383e709ea169428641e5848600643ef87db03ca170c27380e30b620e9c2ec81b52142211c2a7841f1325090e3ed8a4883cb0e9c5398a4903ca0ec427841e581c60e9c2ec81b51cfe10144c9406d80be274c05482590bda0764121806d1e6207941d984e112750ece0cc881484b317b40ec879d0fca090c1d985ad04b10ece1d985390ade25421d9c3a709e10b4e80682d31f61090e00680190bda076465585e707661ebc1d385d9070e10642738f0f1696055c2358243090a43248068b991db61c7c01e854f09ea18742c1850d0cca2304400801288331f6c3ef84190b620e9c07190a100c2130429d4419874e176407181b51cfe230459c826b14990ca605489a8825f16bc0974265870a176485090490bea3b0c0244149870a05220f2c5b10b5a138459f40fd8b6216cc52a405f80be28ea03cc5b11129017e00c80a913a6106450489a900be03f42278da71cfe21d4524877706460e346d38079108d03f6132844e80bf02a44e98419141226a402f838f01fa0bec0f2844e830b16c40c241e594920e3c2708da7149639fc0f2887513ee0ca43bb41858b5a2ce207ec00d0309017e798838f1c2a274c05485ed0e221f5c18886a50d3e187442581dd01fa017c12c85ad01c636ea12cc4e11675017e2a782cd099a0fe437c805f0a92118c12c87a68acf))))) (q (q (q (ReplayFast.packedGroup 6 0x303c70a83bb1de605f47c980a706c609043b183db03e21be409541a99f06115452740a7814e3e4a0c4c6711ef20624031c0631a7d05ee7c98363047e189483e416d818a43c20b1c53f085e0a22068c0f900d7034c2fe403da0e208f43b6402195c213a40b640098bda00243fa81c50bda00243fa83c9056e017c01080ef001217b43fa801d01a1002600482b700be008407785ed09b2034c07980f11be600f42908195072201ac3ed90f30b9a3d9c5fb803902c60d146fa82a9174e2ecc067416382c61c742be8f8c82c717b42bd82d501cf38fc1158d6280d717b43f98009056e017c0108df3007a0f2407785ed09b2034c0798521032a00740db80a10ec201ac38e9037040a011c5ce80b080d714842f6857b05aa38fc6ee8e6500d608b4296853f173a198472d4021804212442f68df3007a148415b805f0776065408281630fea0e447de836f047e06ec1a2901b02f63ea45a686c520be039c5fb8bb30071039e15b805f032a0eec01e8521004204142f681630fea0e447de84910376406c5a686c520be0d146f9836f047e077c0d4903701ce14220d4c021056e017c01e8521020a17b46f9800901a6106c16a81a90b0506ee00482b700be00842488195077600f429081050bda058c3fa83911f7a37cc1b7823f08de034c20d85eb093a10dc16a8583118620f41b385cd0db619ca0b1c5ed1be60adc02f803d0a420084082841b038a07243ed80d0820b0d8c15483ca81a3002401e81a905e500862f687f3079217b43f587f300120adc02f83bb003a008481b8437009a011c358836305521492010c2b700be007400481c9038a034401e85210bda15ec16a82b309b2238c6c4809f125d00262f680090fe617ac3fa83911be6065415b805f004204141a2832b048209f41cc86a521f5041607980f101de077c062860b00722f1431240ab8b920aa426f907480430adc02f85ed00121fcc2f587f5072237cc01e8521032a1244010834520360cac0ba830502f62d3411f8241002e1b141cc831f09a615ec16a8233005e4462010c5ed0fe612443fa85c907220eec010871d206e121c3be907509a604e40f640218bda1fcc24887f507220eec2bd82d50042070c21583f501d60aa424e4021892217ac1c883bb03be031446d8f790156054488f400987920adc02f8105037606542f68df3014200244188bdb01de0eec0df802102c608f46d5860283db0d8c1568ae1050d008608282b700be00740ca85ed1be606ec050800910622f6c1f081590b860714077803d0ba614843f5871d117e16fc7cb854f092e12e42c188c1122617cc00fc97b0bb6256a004c03d0a420b542f6857b056e017c08280ef001217ac0b183c90332180c03581ed0d0500261e4803d0a421d842f687eb05aa15ec15b805f020a03cc07781bb070e174c1dd801d038a06640df85831182226c00f853f173a198488f83c70042002200fc5c901ae148403584db003e0d8c1b2828708ce0d7a00fc40900d6035c0f8849d1a7e44342248b9f1d72350423384b509660874216801f0a5a37820ddc1b7020b0724082416d84ea44fc5704105879204141c382b700be0eec2f6801d02da12443f58437206e121c250416d856e017c00e8105070e06542f6816d055210dc3f58fab084e44145a6416d807a148415b805f003a0e1c08291230312018c687801d070e0eec2f6828503760d8c21b87eb1a7e054688d8daa820b0f2401e8521056e017c1dd85ed003a093424881c10fd6163c0b682b700be0eec12681c10b36163c2488105007a148416a85ed0af61d840cc8e651bba0544296831b1cad093615b805f003a04141c3824d055207140ba90730dfe41c46f482e11eda13ec0b2424d856e017c01e8521003a0e1c1dd81c501d504161e4803d0a420adc02f83bb0bda007408284910382136c3f5858f0b3605440b6c2a91cce114483a81ff02d905460e285ed0fd60adc02f801d070e0eec0a8824d00ee3aac75a83631fc909362f687eb056e017c01e852105aa15ec1dd828305a60d8c126828a85a700741c383bb032a3ef483a849d1fca39cc171866105690a0e15b805f051209367e7911e82a3002c1ed8f9306c6127437f8eb8820b00f415b805f003a148416a85ed0af60e1c1dd81c501d60aa428b900903e2447a075c67120e602ae1b188de80f7447c2008232809f0f2469f82b51d8e13ec22f403d861607242018a3b022a0c2c15b805f0bda013c075807b01e203cc0828151007a03c407981510fd60edc0408163079202c2047c4e7032a170c047846b0b4d01ee027830b070e0adc02f85ed015601ec3f585c309ce0eec7798195011e11b4412815904160f8476682f70e3e1c2c5708b4c81570c2c02781c5022a02aa082c1c5015715140cc80aa81d7013c18581c5022a0adc02f85ed0972041407880f309b603ac0a8c56b201a082c0a841ed8776180c22b824c82c70a0c51c8b9c820b013c1858387038a0adc02f85ed020a136c03dc4e707763bcc0bb817d0bd206542b582d31f62082c1f38fbd0e161874315807a820b045425c80eb8a8a02ae2c188c31d0607b449c8a471262114c377404f832a17a415b805f0616045421f84f101e203cc17f87ad01561f6c0e285450332160c460889b08b206dc1e480eb09063bfc2a4865d009d03ae0db85d50bd20adc02f80d70b921eb42418105009e) (ReplayFast.packedGroup 6 0xae004801d06720cf400f8019056e017c1dd81950bda13643cb802f00560a2c14282c91f263e643338011092207040ef86c70cb2163c1c79019006640a2015c239047e033c015402f8776002c3388f9303820d8c1aa858f03be054c43582ec803b007c15980190bda007426e80810af228ec0df80e6803b007c159801900120adc02f83bb0bda00bc07880f309b2175400e885f178a00c48878f7b078a022404f8d830456348a018c7052292015c82d81650861007600f82b700be00bc2f684d901e60acc004801d00aa0f1c07a803100021c443598d8b1381007600f85ed056e017c01784d901e6006400483bb003a05b403b905b02ca1e7c22f41659dea3f7203bcdb1222d007600f82b700be00bc2ea85ed05660024388870501f217dc4618e8300ae07ac00e8ccb03bd015e12082790df234fa017c01f00120adc02f83bb0bda08b40178b8d00ee3ad402b805906c60d5411c824103820a247f286c70b1e3aac0239157038a1fc2017c01f00120adc02f83bb001603d4017802d0062142c38885d519e208dc0b2422d803e0acc00c8009056e017c1dd85ed045a13641268257050a14fc132879f0cf20fb422e42658bda1364159845f1b6200a212bc23902ea2f7c6d8845f0a7e34fa126c7150e0a452412682850a7e10d2126c239048207cc37c8028845b007c2f684d9045a3e5c015c02b126908b600f80190bda0adc02f80090baa136415983bb032a1c4407c8a3b0bee2304489822d0c420aa42108fbd046f0e3c068422d8e0a1c4400583bb0ce23e4c248836306aa08e4120816301b21bfc20386f908be362c6d88000843b287462a898a843716447fa41b78ec62eba0d5c4cd09f6117c08f840082ef03bc1dd8ef302fa05dc41281a7816e09920bac36306aa02820b6c36306aa41c2096c5f50bae292a050d11b179d00c61e38ce2803f00240ca82b700be17b400f80ef038607242158031055208dc19c826d201202842f582db0e8e12040ba86c3084e02dc2108fab10ae0dc47d4812d024e1004671412d8fae29cc2f684b9099a15e43d3867f203e04fc2ea85f7118620f40d1899281430ce4154842b0fe20e442e4849d09f100c605082b700be007c0778031092200243eb842b03860eec203804d0d5e3f4c02886111f320d8c1aa8bdf05da1e8c6ea8f4b1fb600b409384cd059a08ca050c2b700be007c0778031092210ac0e1800907763e641aa80a106c61e843c980eba0e241ca050c2b700be0eec00f80ef006212447cc83550386002421580a10ce201945b481051e9604b407587971f5e0bb427d85ed0af2069a096c4cd025a047c678852f08020d548888ca6825b118c22f87a30f2a321a050c36909220eec70a8bc902fa05dc3628ae1014e04b41f18e2a806317b400f81c90fe2172427c86a5056e017c0048711072210ac0e180ef07761284050848503560c8c3d187a1036e079c0e0859b0062086c086816d037e285210dc4fb2002081601d82ec8063049408f80312005079e3388f4b03e60bb20dbc2b700be10ac0e481c30bda13345eb811f08020bb409f81e70a0606f42a885b9036e263a0f3ca4b03ce109446088c3122620f4059912f0bf611120f3c991094e28120deca41132206de2d9829683570adc02f801f0bda07243f885c9077613e435280ef09420e44215849c834f28640b6cd5f0aaa156a050c2b700be0eec2f6801f03921fc43d681950722172427c86a501de12841b7823f0d3e00240e18e151de6212c412876302ee0bbc05d83230f461e8405081e7204200c40938489059a04366af898b13fe129c50f40318176049401840a18a5e0fe45eb401f80120adc02f85ed003e02843ef82db03be06dc06288da814302840e2889d0e221fc2050c339046e0aa40ca86210776077c1c387e51f7a108414782e720e23d2c0ae80031fa6095c050801502c61e243c3907f09f6032c230904481b326d42ed89c681671744507401f80120adc02f85ed003e1ebc3ef81df01b20434082841b01650436062838f0f5e0eec07880f317ee05b45e281bd04fa2d32059c009003e1f7c50480090fbe02c6150894c803f002415b805f077617b40588521016615e400f81c50b9603143f8871122ae06ac352812b037e0adc02f84a1071e020407d81f306460bb40d3810c837f15442aa8a12821b3494495893b124624c44948375021902ce0588009056e017c2f6801f038a172c06287f10e22455c0d586a5016604ae07880f303e63eda059c5ed038a1fc400485cb22ae1a940d58711018a148415b805f077602cc09587a30f4207cc7db81bf00b207c4119401f8162174c00482b700be17b40ef887d0fca07c422788c11226007a0f8c5511461007e00f85d30be506fe1dd816317ad04ae388838f01f707cc24e8bdf093d02c600482b700be17b408a8a3b01b2077c19e87e50256066407d84db0bda077c04080b1173a19843088617056a1abc5cf84fb208903ee0db80f30bda03640ef87e5067a17a41dd81bf0e921e043c3820901f634fa0dfc5731c2a03642f483bb181e151c2a487330a6a0fe45ed87630c3a0f6c7638baf1d4e316c2fc8f9112d234fa095c0090bda0adc02f8a3b022a0eec779817702fa03640ef87e5067a0e1c0dd81bf0f0204aa0dfcf93014e06ec1b184070dfe411410d852705c906ee7c980a706c641c2095c5730a6a)) (q (ReplayFast.packedGroup 6 0x27f201fc5ed0b021fac02685c90fe60f241c38df300560adc02f803f0552145c24e80470b3a39cc0ff875b00f9011e15481cf070e011c1ed90731fca09dc22888e904f60c32023c4cd008e025c170404d8c22184c265403f856e017c00385ed0fe60e1c1d7802b039e0f240078581099a1fac2e4803f00aa41d40268f5d089a013a02ac3af0a3e0d8c15582870a5e403c027403f899a0f241d78fcf007e3d74027404d8b3a13343de870920be444c06182e107f2168408b8fad0a9900fe7e78ea5099a00fc0f9804708be0464039811f1f260b846f48bde808f0fe41f285f90d8d00fe26680bb00ea0b8418c845e801f3e8c8398363001e3e62012c025118100ce570850c805f14ec14e83b0805b001c4d4402b926a0a744e040279a7e111c3e18400804b39fc4898935004a26bc5aa89fc804b1f341d289f6803b15bc005c5ad14610026723828904021d8a003c009000e0adc02f800b003a00642f6802501de104c24c81950c4208e443e802c804b21f40ca82390e2e0eec2f6802501e203cc01382c903be20747db402781e603c40ef881d221d00960ca823907760a141458667004a01746ea84911ddd009600c887d0bda077c2be803317d9007615b805f0012001c43e800b0bda299421581de802316cc2d7898c800f004400480070386100c2e9802501a61f5c00e402580220adc02f8009000e002c0e184030ba603bc38b83bb01a240dc2e2804d008e1ac4777863d09161b445ef87a31baa1664835401f907e230a008c009003e1e84004801f0f16002c00382b700be03bc017849100120044032801f0f4600c41dd83390e2e00ac09d80a7007e343c7cc81c90bda009c702827b038613cc3b481b104d2384c570861f07be146c16c86450d2601540128127012a0872012c1010246009202acd5f0606067c0c18170804b0fdc108841d042e020c07288291d9223c401286fd0daa380a018c3d7099a116a017c0070bda072401387f08057170c1f081590ce2166428e40278012007c19c8323056e017c00580070022070c0e480ef0e2e1da41dd81950f6a1eb41c890370fae121c34f87a300621e2c3d08163094222fc0538e1306de0b2c30e90f50c8e080409f85d5004e01a40928073019a12fc11985ef1496262c14b89fe804f0c8c2798d0f004e124c247851307ee084487c80cd0c12107447888d9094a154c704402797ae049c25c8489021a009c2aa898b0b6617dc460891300560362013c1bd1409007e15b805f0012002c003801101de1c5c1dd85ed003e00bc0138491056e017c7cc835502ea448c0dd8d0f00c5009e01381c90fe100be07782a90a8240240d38016804f0eec38b80ef003e0e4481b848701f5007e2e183e102b208f40b6802f0a3a13a475640118ada082c0bb4007803e001c00c82b31476174c00e81c501622822003c00b056e017c00880c5000e17c45ed4007801217b415b805f0016007c0088a5709b60154798800702ae2d2c0e2838f0b861c5c0ca80270bd6381408290c90d860bb42d08fd309f6125202ac0c51e62071438b847717da2f6c019c1050fe100462f6801103bd00c615584ea802317b4004800b067a015c15b805f07760e1c3ef8717224601540088363006600c202bc71707c222fc0ac8f970aee136c7974055870e0eec0ca82a920120a3c1739071037100ce5ed82531d461282018c2ad06c6448c1dd802f17b6094c14281bb1d463dac89d908a805f0f840ac8f97145d004615b805f0012002c19e8387224600443ef87170bda2f3c796907101420f7c03781890f4e11f42bb84db0185004619e83870e2e0eec2b6820b17b6209400881ba803f002c00487d7206e0adc02f801f1696055c01780471dde188c16b402f82ae40dc1c887170776121c062858702561284184401f8bda00243f281de803b03e42fe400b856e017c00e801f0012002c0ca823901de12643108019082621f42f6802d8fe20eec1428667032a1eb41c8836f027204140e0802f0d8d002e00f85d5003a0adc02f802d091603bc1dd82850cce00240e1800b1baa12440e086c701a200be2c7804d22ad002e15b805f003a00b40e1801f006200642ea80d1091603bc1dd81950f5a0e4454c836f1f260aac082800b0386057475182f4805b0adc02f823f0482007c237836b06aa0d8c00e80ef003200240ca85ed006200bc19c802d0bd6070c24881e70c2a1f5c2e78510805b002400e802f003e00c400c85d5056e017c01681c3067203bc1dd80330c223a8c36882091baa002c74281c121ea163c81c9156806709041aa836301de0eec35891570b1e079c0e0402f803e00c415b805f01de0eec017835506c63cb4339907501d61322018c0090e2200be2ea802d83860342015c5d30bee2304489829b0165007600f8019001217b4159801d147600ac26e80810af206fc6b187a1045e3982015c01f0032002400e833d06720adc02f83bb0bda00ac26c802f01e6217c1e3802d006243d40b287a30f4212aa018c0090f2e0072017ccfb09b20eec678849103820d5412081630b1e077c7b3805905123a9475186f901921e8c22d402b803e0064004801d067a0adc02f83bb032a17b401580f101e613643cb802f00620b247db81de806317b400c82b309b209e43d1905b1b62108a017c02f02ca1e843d18462805f00bc3d1905a805f0d541b18db10409) (ReplayFast.packedGroup 6 0x64781800f000e100c0d482b300322a340128582801f00ac00783070bda37cc00382b700be076c010802700520f2415483af070e013c89180510fa21d443ab8feb016e006c00b823d174500a62f6802b001e001c18381db00420aa41e484370fd5009e15483c9075e0e1c027802907a2215403186c3007a200a010c5ed000e00ac007830703b60f2415b805f075e0e1c02780270a9e00cc45c818700520f5c26688310fb614bc114845d08ca045c29f828505120d8c88d802080670f241d7838709ce00a41f38032809f08fc074846d015e3bda020c4cd1e9100fe07684a0804f17b4003802b001e0c1c0ed83c9004e0104308803f0afe1a0c88f811f024a01da01fc00f00821c7c3088615000e009c01582b700be17b418381db070e0ebc1e48187005217543ed8831099a01540278631203e084c09f8095007e015c2c285b10b6601e452f877514f9015e2fa88c1118639fc41e81a113ee2a5c4c8403f81fa00fc7ac4055823201cc0dd404f899a17b40038307009e076a020c5ed000e00ac007830703b60adc02f8387075e0f24013818700521f6c41880210a3e01042bf868300aa2f3c45f81ed0c4608045e24055800e061c41882b700be17b418381db075e170c385911f0232047c0928009080e13da020c51f07ae1334297805508be010429f81ed179d015633e8dab0c2e1abc061404188ca117c795853f03da0a1c172888f04823f4c1704027856e017c2f680070056003c18381db070e0ebc1e4802900c60d0427385c300661c7c1ef83e71f623b34341813f004e33b415a82cf008201542ec81d70be9015607e840c8083230c0eb883d00820a4c4e24041a26a264a01fc83d01fa294c1b081a307022a12013c027023e34fa019c06300d2384c01940299be61fac21b90370d2601042438363094203a4076811d022e13f2007c02b0052003c154830f05aa17b46f982b700be00fc1a083d10eb21fd403e8451070e073c1e4851704f641cc16280751bc900fe16a85ed1be60adc02f87f300ba1faa007c007005200ac15b805f061e133416a854f0bda003c1de83410bce1fd41e48063007e015408c811f00ae100467683fc80ab0f641e48387099a013c22e911b0c620fec1558080807f0f246d5804f19da00fa007c4cd0fe61fac1c383af039e0f24026800f008a00fc0278ec719da19ac2a4403f9a7e111c03a81f280530154154802b056e017c01483bd0bda00fc2bd8df3000e01643fa83870792145c02887510eae022488f811f024a100402b82e680b3015401582b700be00a41de85ed007e15ec6f9800707221f6c02680ab03b613540c980c505f60b140f982dd047e3edc0fe863b1d3a443202bcde90c7e0b8202ac02b056e017c01483bd0bda00fc2bd800700ae1fd41e4805900aa3b1c03287fb223d019608c811f19e233b420090e917bd0156003802b056e017c01485ed007e015c3fa83c900b20e1c2bd80550c22019408c8fdd200a447a032c03f005217b415b805f000e00ac02b87f5070e073c1e480550c220ef42bd8289050a1f4c1b181511e6e01bc742885b223d015615b805f077a17b42bd81ed179e43a433e911f0056015402cc4cd00c9015e1de857b1be617243ed804d03b60d1406280bf00ae403c02c80e901da09e48784059818a061c0bd8059223d015e0c98391077a07b483a836f0e1208fc570803901da0a22014c5ed0fd617243f983c90056073c15b805f007e001c01482a9070e41d438480510eba07fc13b84ff20e501461548387057900a602885ed0fd601343f983c900560adc02f803f0af600a43418fcf201e0a24076811920b613ec07b402980a200fc2f687f3079200ac15b805f075e15ec88f8119023e058c678840100f600a413d822280a300fc01584cd024a17b43f983c90af61a0c88f403f8bda37cc01582b700be00fc1a087f5070e0f2402883d110aa109c0bc818100ae0b12044c72117462ffc5a482e680a30adc02f803f0bda0d043fa8063079200ac02885810d06019488f811f00ef33b403d40658d0617b42c08125223d014603286130bda0adc02f803f06821fd41e4802b039e0e1c26683d900ee446c80f805105563a14040c0b705c101de03283d90056133415b805f007e17b41a087f500c60f240e7806f055601dc1708de90c7a0bac0ae80750bda013c3fa4077899a184c30a811f016e0fec894406f87b200ac26686150bda1fd40e783c9070e2ffc742820900de3cb4170811f009d01be320844680cb0adc02f80070bda00fc1a087f5070e0ef401581cf0792003c03185e71b5601a42868ae109da151c2a6858108760192034c3bd0fa21d3c0db4065856e017c0038387077a0f2400785e70a1a2b8427685470a9a110c02740638d8a1d54286403f8bda1fac3f9802b056e017c6f9803f00bb0aa402685c907920ebc1c3907500c61c2408e805d0eb62e8c3b190a504c1018e154804d0b92073c1d78387093a41d4384805d0eb62e8c30e81970b5217e424d8f6d111d017615483af070e01f422881ff03fa05e45d18057816e006a01fc03f0bda1fcc1e482b700be0ebc02b802b056e017c341911f0232047c092840119e201ec81d850a80af00fc2f687eb009a1fcc1e4802b039e0adc02f83af070e001c00780570a92408c88f81ab1d16111a02bc4cd07f23b1c33e8d3f00ab047c03d40478746))) (q (q (ReplayFast.packedGroup 6 0x20f42459101046a0ae41a7402b93261cf4460811b13a5008e16f83d7129202ec09b85148023100c00389e3003602dc3ef802100222922010c4e3148d006e2018a4b016e006c0e780b70022008c51280211492426c4c9401b800e278c52580b70022006c4e9802b039e264a015c02318c6004405b837d144a1eac1d385d9032229244fb8121075a0cec73f8913043206d4139903c8037001c057801b13a62304489806d13d2009e52884e3149d004605b87db016e1f9400c8a3b00460044014802b0b5e009c0684011949602dc008802d004602dc00d88c113ea0152016c0b708061f9406980b7004600b4008c1cf0021034e011812f13a501560e7805480db34bc5234055802200b40368a4f132a270c02a83e8805b28ac0168a2680db155c8a888c112263e7c4cc806d138d03464fe82a513f102de504800713c6289405b85af00460dcc2ec85f71196204c1979086814b001c4f1409998c627da035cc6300d201dc01983f080ab01ac0364023935207244d481c3004500de50180791419008e2f681db000e00dc4f18a0907360dcc07783bb032a004400c84990d6e264c01184910baa02dc06985f71182230c44d883d1d06068c0a08a251476292423484b110a61bb404c402389321adc1b9802309320eec0778239050a199c35b8195002200642f6839508e6034c3f981c1016e3bbc2c7912710921f1437380a4806f0ca4071803714120dcc00880190baa02dc2fb88c3107a264c0c781a50346422404a813f01a2015451d40d193a6020e2fb839d019e292202ac5d5016e17dc46588131186225c46087d7010601544e6408386e601f45234055872a17542f587af032a27544e790ad08d217141a682150b1900de00c80551475008e00880d1004612ec51586531451008e00c85d50bee449c46088c314562904528889b107a3a0c2348037034a068c3dd88530962020c01181410d2a1a5c37683f281a300444cc80d1224d01564e98a4b0022175405b8a2500aa264a072c5571329034e11c84730531034625d898c80ab1afc0ce8357122e24644078054819f0df44618aad119501f61ce807c819b0df42d9807c819317641cf847a807f00fc43b40c5895a038406f858d101214ac36b84e481870c8c17440bd908a22da05cc2b3008502de0698042816302e420240af81f2010a02fc2b700bd02ae127815e814f13148278e80814312e42fb88c3012320f47418090812f39bc0b74093a0a625f2048c507083d023624383d7099a073433e846481130df42d68147003d021604282511afd02160f78e20803f176400f85f480db17642d7806c8103176444340778bae01da03ec5d30aae193203dc06f10e901e613782a280ef0e841e74059898a016203ac83b107a01bc89e40578b66063c2fb88c3119620f440985fb00ae394a039c3a9028501be73f89130f0501ae41d80699cfe244c294906c80cb0ee41904063812a231a02ec7810e262d3202cc73b0bed015e1bd87ab0742091c04240558ba6148a028c8a90629013626085828093422441e88c30aba0f4c18940478bb62104038403f907a00f673f80490369003e2ab800e80670e7c1ba85d90bea0f3c01984d1118100ce1ba85d902d217d2016c3ab0549003e1d1816b0eea161482440098b6216cc53e400780120adc02f803d000e17b4007883703b60ed411c8193035d003e0198009056e017c01e838d000e00b400780f901a617542fb88c1118639fc01f8113038e185c3618622807f00640238301135100b62f68033005a1fc2019c009056e017c01e82390c02001c01f87d70066100a01fc009056e017c01e82390c0200b44a980d30baa00fc05e81c717c60b4201fc403005a001c00885f71182232c73f881308160c0401f4047947e3a7c4c8403f9356089c4ce403d800e17b40ee802d80120adc375805e801f1ebc1de8c21071a0304007808b0205003e1c682390182013c2028263012200fc00b400986b6003c0048007005a28944d489c1149217640e782b3115900b60078009144a00864c989c102222922004c35b0042073c01685d9001e00243ef89351492292c0cc888680530eac0234021800e17b40ed800f0012001c15b805f0fbe075c4d489c11326292452585d9070600844fb8c63147600a438b85c31f62099c2cb8a18807312fc2fb4029949626a42ec8993075e28c40a4847f0ffa40f425483cd0bed00861c3808c801f001c00480210032003c3eb8029087100ce4fb8027135100a6388867307220aa419c82e70c7a00a2015c0190766288a014c33905521c441c88bce804300243888391000e17b43eb87e50b920134188869f09de003c303802d00520fac010839f1482096451b40298bb217b40038415029a181c00482b700be385430e8a0913ee27045258a3106ea16b42b78737025a17dc49a854f22b212e4027852f07f2024a013cc631495008620c8a04801f00243f280071fad0026007800901f2100c00d88c31d0607aa00dc5d3003211c2004c35b001e006400387db151a00240e7801100d5002600d800f0f5a006400382b700be17b40ec8cab051a08fc2e6833705520ebc028862520ea00e438d87091206374c004401b801e006400387db151a006c0e7801108e223044618e7f122620f4010802503520ecc54b8817067d009600c8a230b162642010c9a3130221344cd401b801e) (ReplayFast.packedGroup 6 0x172c00381cf0036061401b8099076a000c0c580a31461000e0aa8003005900de003803713b9002e49a80231352001c4f18935002202fc010801b0016073c631804f05a23b7c504837313ee07f4197855880d700442a7855505be2862019c01b00d61eda005c021126a004400d802b039e002c003801b141228c42a880a300660dcc4d940a380360a8c035c06b1181024625f8ec080e724d400481cf12a5006e4e980210852006c0538021012207241d491550b8d01564cb90891469004e0098a4680370084214801b00420024053809101520154039401b812202a401080a700e6006c05e81f70146292205ec0bd004202440548357122e20f48448a30817b029c4c9407387520adc49589890d7e0d5c00885b311fa35ac48b80730972153c41e89ff2202231c09f877b047502ae531874315f1006e004801b1269029e01084290122071404880a70386045468340a78122008c49a40a58012006c3da80191476174c2d88b2304e2029c53a40a3801217b4440400f801e422202cc0a30012006c4cc8a2b1276175402c40a3801216cc2d78a6e812302444d4406f80de43b2048c09113a5024e0048998812313840104041817e133402040278012009a047c0090b6616b453a4061801226ba025c83d214e4402010ca4b0013001c4f180210bd6065400487af00c200440118093009642d45188a3b0e8a1b040858f0f0ada01fc0be854a8097012c4c9406180960182036c01100da28c2010c04b0041019646183d70121012e02581c30096004400480a300ca023c51d40658146024c2d8804b0022172c05f806500121ebc052804f135228ec2ec839f0bce1d145e48a310d8a22dc483890f1cfe21cc0d98aa9069217dc0b380d70a9e12e48268549024e08342978fc4814b26a451880bd13a5028e04987b50096004405f806500120adc2e980a3014a02ac02889a9073e28642aa832f044102ae05f8393103a05547a18e96814b0a54032402d872600b441340a3812601e4518409380121f5c524408f8e8a179c0c987af09ce3c3c2b6854308d611b41ee869b1dbe19943ea82fa80a31334299402d84721044055400f907a1792004ca470126003c004804b00ca00440e1802d00a221ec43980a30a9e28ec2f581950f5e139c787843308d611b427a808f169a40844b586651e89028e0e1859f132501460e1802d06620dcc11880ff1475012e22580648013003c00481c30027264c0248a30801301840cc80650012024c02581150025012e74388cb102642b41ce80a30b6a004a004c2b7001217b400c80b905aa15ec032833109b20d1c71f4013926a0a7c4e0400f801217b40ed800f00ca029402589a901260e5c008819306620dcc3d785d901aa096c43a8167113601442438a3b1382179c27382911e1e274c233846b0c1a13d435b8013020e0fbc50c84bf09610106020846d019d01462ec80d510f621cc1358a30809726a404980a5002222bc37386ab072e02fc17d813f00ca0cc41b980d510ee219416381e10251003e4d48065001e155c2e98331073e083c4c9400f814a01940498011072e0bec02889a901260e5c008848705f6174c198837301aa032412d800f10ea035c0b38e7f1b4e27dc4e9804f09aa0d6402540518ba604fc0288a3080cb0024504404b80960ac403240518b5a014413540d3936e415c4c440d18576257a067d00d0ad60f5c2dd852f11ea3b7a066c827029e0d0a052c00909ad024e2f680090fe9018600490f280433f5c004c7db0fbe02940048011039e008451d8a491326291c85a86cd146201fc50c4009814a1f6c004400d81262ada004c7df00c207140668115126a174c0068389019e002426085f71186293474f8994819f138c52440cd926a01840e280830176033482989c2819b1bc460689c08177414c4e240618fb61f7c52489a9148e16c42ec9043121e21cc12a40218042292202fc23907123adc0458224801b1f6c02f81c900c2003451d805f0152292427180ba80bf274c524805f13c626a405d88452085018603081c500c202a452489c1132603340e48934819b303437880bb8fbe291a030c9a913a60e9c52485b10176264c0e7819901ba018205dc9a913a629244e088a71b4d02de4cb8a4d009228d2041c1d7123e265c1a9899480fb411c8448ab480bb0afc8804023814a070c0fa80af0046004403e807909c628c4523839b00ba03bc2488167009e0efc0608edd04721b1414281f905fa27dc3a38fa911120f8457086350212066a03ec0230b621ed42e980111326274c85a839d010628c406784bf00fa0d22057c1c303ea008c4c980790ba600445258a310742033c1a4856500fb153c036c563143101564c98a4b074224741ab89d28047070c0118a49005b1f5c2908f030fb628244c985b30e7a230c465883d10ca204c4639101211204fc04a80710b660dcc0088a4713ee28c419880cd00fa0d2c4e9804f01de103c269849113823ea412583e10c9e0b02015c0c10d560e5474b4023838607244a98a49056e00442e4802b141e2664016854f0aaa16e40118a1e805b004439e88c3107a422451b90b70536271a015c0110b920adc290802b0a9e15542a8802d222a27fc011c70f004500b6023802d01de27dc239839a805b004451889d3216e07da015ca0907420dcc3d5802b1326063c2d9873d094e35ac46188730d6e)) (q (ReplayFast.packedGroup 6 0x5c02c85b31476008c0d6813f052e0c944fb40238b660e841b987ab138227dc51882a700e20c940a3824900b9005e0008551008e261c4f8870f002d005601085d7001e006c02c85b306fa01bc00a80250e1e005c51d8417035a04fc4d480750345005e01189a90b6601a400b806a804b282402c802100de004400d802b001e175c00d801f1476105c52389c1135242bc03d8056803f14847814015803601bc00780010bda07c400a8a3a802f20ec031400f8036003c0128017003e1eac2eb8059031e16cc1be85f5118200d401b85d70b6617d4461883d21123a0c0088009005a009c45d9083015e129c5018a050a7a282a01ac0590b66007c2eb85f511820df40c787ab002e0094007801b006a00de01b83a5054e35ac09886b7046a122c4d440378392267201ac0590b66007c2eb85f5118620f4880813f2112232c40988c1122600944fb905d0bb601c45058a03035a281200fc00f004a005c020837d0b6600244fe89af03921754507876b0f31005e01080590bb206442d9837d0112007c2fa81450282005c4604027933e157c4d64025801e00842eb8059031e16cc2fa88c1118620f48449101028a050400b801b001226a405784171475005e4898e7f0f561ff4836903d018a205a00ac41703b5003e0078035002e009c2eb80150b6617d446088c3122620f47418037007601e445d804d147600942e1826700ee24da026c0090bb6036482c89288077175c2d985f51182244c49c89fb20ae176c08a89c4806f175c2d985f51186232c40988c112260004004805b005a420c25380d301660452016ca0d13f60c942534015804e175c0078035000201342d8837f02e617d434988c3107a3a0c3dc86e7005a045451d802509ce170c01b856d1dfa41dc437803b02b600540658001010a260a01bc5d7009a16c402a402d806a005c013804d0b62175c2fa88c1122600040164027801e00d403780410b66019c0138079006e28ec00c84e70ada170c20f85a2802f00d400780010bda01bc02c85b306fa01cc03085d70bea230c41e8e83118e440404a813f002e01e40b9862910a6027c34986e7126a415c4dd8a2f129221bc4dc84c72121005e2d985d70bea230c41e88c7012a0cec00d83b5000217b449c874320ae28a44e280170472017c35486190e9607fc75684c306390186007803500de016403985b300ce01e401b8a3b0032139c2b685c310f2107c8a2806080f3006c08a838911261cf2039c37d0b66006c03980270bae05cc2fa8693118620f474188c71176025449b8eb700ef415c4e14027804e0454004893b149e3fec4e340738b66006c1da80670bae17d446088c3122620f44638939149a025404d809d138a28a408a805f119207fc44640678012294202ac5f511863a0c45d8001132901360008996802f0f5400b403580aa175c01a806f0fca01342d985f51182230c489883d118e025403390570e86058400d81151d6e176c35589ee809b1f9403980770fca01cc08a804d1182244c2ed89f680e700048aa848c80b724ac0388928806b01540378059126a1d0c2eb80010be6006c00085ed006a289202cc00113250156020805b00de1f9402a80010012045439e81a900b227f452788c5115e0c9c1b6405b808201bc02880558b66002449d89c7098202b2028c001003617b401a8058806f00242e9893b20ae271a01ac7ad0d56005e00b81d8801f00040078a73003600d42eb85f51186232c41e8813006e0df446391012112025402a813d02e6420c4f9869308f226f475b823a806f00040078035006e263a00bc195076a08e41c48eb706de031c05a82af17b6016c00b4037800229cc2eb85f5118620f42518054806b003c020803500a2210c48880090e1a2942016c5db130d003e01b85d7001e01e408a80010b6617d4461883d2202422409e90571379003e01b85d7005a01e4007893120ae01cc4de4079805a01cc0008037123e01de2eb80010be501ce00d8239218500d60048034806f00040048037022a0792037c00121e5014608a8001011e002403e893a808300040494037800200244cc8035801e28da016c001003229ac0168a3b0ba617d4461883d006a006451d800100aa01e44c789310e86288201ac00100120bc403c80a4805b0004535801d005a0dcc1978076804b000408a8024805b007401687e500270004009403380023e92016c00114d6175c2fa88c3107a02ac068401d80020162001c865201a0b0c7d8400180020a840014001800604040cc8003004200045048a49010200b2000c003054200cc50487e5005a291c00d8003020216d44e0800713c6078c1998199000e278c00d8003020216d44e0837b006a00842f68605000228ec00e84db1f62403408786e7027e080c423401d80060074010403380661f9450440338006040400c8a3b017200845238a090c0a00b60e289a8801700244a94003926a000c0e189a88007002c01b8033005a000c01085d7126a001c008801b13c628ec1b98051008227dc50c818d012100ce010800b006501461d085d7064a1cdc63587cb21c100ce0c285d7000e278c5248a31116e241c037890e801700b400d8935002200ac1cd4003926a008c4d4800b126a008400885cb000e02fc039801b000600b404c80cd0316014450c8555006600de2d88a48805b24d40e78a088007002c49a80210022) (q (ReplayFast.packedGroup 5 0x178c1e087690fee261c013802280130744004800f087a261a004d03d102e000426781d10012008443b807113ed00863288e83116e00ac4c780df0d7216f4010885280571ca400080250ad21112004c01b149207440158009132500ae2ba8a4680230044001401b8006072c3ec80010056006a013c02707fe282a013c335065a27aa012c5c30b7a0e1441e8e83083e06943c785a1043d008e1bc83a1078621d42f1825b10ee20f474885bd04be00f2010c04b0b29007e3ee8002803b072c001400f801e025a00dca4b0033274c27089a8802f0cd47484015932607440014013a10223fa008ca090fd2291a007c5bd08e900361d585e3062e245c423881703661ca422040018002010a005c3510d69001e1cf85bd06ee23fc12d803f10e9000e5218001800e278c02c8003216a16cc0008011001e153c00585c30ac60034273841f118601b401085d70071003650c85551475002e02c8003001342d4518400380062922000c003001e0004010800900b22924005800d1476004c2e182670d75004e0068115216a414c4de400d8aaa175c2a781f11432170c2d983d70142014a005c059001e000c00080210012292485a85d7001628ec2d989310b8601fc13385971259002e2d9854f0a42448449880530b860f5c05040098042016449a874314490006001800f0a9e004c2d98009001600540008115147600bc2e184e7001a01fc20f86bb221100062d9854f0002148416a88b9149a170c032835c802b004c004800b0092155c2b081151476005400b807f0de2442460689b8802f02ec49c4015800202dc49889bd11da3032005c019001628ea004c013001225446968015003a162451d40138002020a005cac30aae1d0c513400380161f94001801b0022002c00b800f00260e2c1d7854f003e28642b08a46803f121c02787ad201a3ec404687070a5e065c0998135174601141fc8030802f3c0c007400380161f94005801b075e003c0118003002e007c08a802f0bae045451d84e7006e17242d987ad0a9e006c01981950bd216ac0cc846b08da17dc461883d220204fc0fd851907c23d144128bdb20ce14d43348f38802f005408a8016800700040728115004e260c1bd80e50ace024c1218987132a0a9c70e83270ac2245c001898a8047002c1c587ad001e153c01185d7004a045401a80370b9228ec0178487005900de00c80b9126641444df4035804a002c1c587ad001e153c00082430b8a009c2438567005b139c019819502fe17a42d58fbf08d612f2013c0191321009600f800e8047002c0288017800200240f240158012155c527400b801e006c010801500de00440158a090016) (ReplayFast.packedGroup 4 0x381e9003a002400080071412006c22540019352001400381e91492000c00080099382001c13f4005800e000c52587d90009001e001814b00060f040088007001628ec0d88e3d03aa0022005c0070006052c00181d313261f9c524838507820044006800f1462278c3778811120e40b44fb400794961f840014005800a26a400e81e8800b292450487c7000a291c1cf81e9002a097c00584f3002628ec2ee8335000d004e1cf87c7000a291c12f89e300060c5c42388770eee12bc2f0832313ee06cc1dc8ed4801728243e38005148e005c51840099352036c49a4005803e292a000c1b10002002410381d5141200644fa883b10ea241c0098e228003002c00289e303620004060801905520e340458239016224041da82cb04b9002e0ea8a088013178c3e380290362000426781d10016261c00790b513f227c40ea8575004a00345048917108e061c0da80e10011002e1bf85e3048a081c2de81d5141201c461c83250a0a21d43c78c6b05021bb437a8e7f05f21a1c32880870369001600080c1099e074401089f713260de461c8c63011600042e0878f0d26086c626800b02520b842878643004627944f084e10ae2212c2a189c9000a337a011c37918721e3c34988530dce0e34131823506c60be441d88751c461ddc09f80c28043)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33640 : (runProg 6 (evenMask 217) (s33640,get4 s33640 0) p33640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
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
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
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
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h56 h64 h76 h80 h88 h103 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4105 u12 12) u56 56) u76 76) u120 120)
  have u81 := (R (R (R (R Z4106 u12 12) u56 56) u76 76) u120 120)
  have u33 := (R (R (R (R Z4107 u12 12) u56 56) u76 76) u120 120)
  have u97 := (R (R (R (R Z4108 u12 12) u56 56) u76 76) u120 120)
  have u39 := (R (R (R (R (R Z5032 u12 12) u56 56) u76 76) u103 103) u120 120)
  have good : Claims4 f s33640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3323,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z981,(R (R Z5003 u12 12) u76 76),Z981,Z981⟩,⟨(R (R Z1813 u97 97) u103 103),Z6212,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u80 Z2479 80),Z7525,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3632,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1192,Z5213,Z1192,Z1192⟩,⟨Z1954,Z6496,Z1954,Z1954⟩,(R Z2678 u84 84)⟩,⟨⟨Z353,Z3861,Z353,Z353⟩,⟨Z1388,Z5751,Z1388,Z1388⟩,⟨Z2152,Z6660,Z2152,Z2152⟩,Z2973⟩,⟨⟨Z558,(R (R Z4904 u12 12) u76 76),Z558,Z558⟩,⟨(R u29 Z1508 29),Z6014,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2294 u76 76),Z6965,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u128 Z3079 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3373,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R (R Z5022 u12 12) u76 76),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1830,Z6270,Z1830,Z1830⟩,⟨(R u49 Z2523 49),Z7547,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z265,Z3690,Z265,Z265⟩,⟨(R u24 (R u20 Z1218 20) 24),Z5464,(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨(R u39 Z1981 39),Z6528,(R u39 Z1981 39),(R u39 Z1981 39)⟩,Z2769⟩,⟨⟨Z392,(R (R Z4734 u12 12) u76 76),Z392,Z392⟩,⟨Z1412,Z5800,Z1412,Z1412⟩,⟨Z2189,Z6718,Z2189,Z2189⟩,Z2993⟩,⟨⟨(R Z693 u16 16),(R (R Z4927 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1557 29),Z6064,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2322 109),Z7084,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,Z6367,Z1852,Z1852⟩,⟨(R u113 Z2557 113),Z7706,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,Z3758,Z289,Z289⟩,⟨Z1329,Z5531,Z1329,Z1329⟩,⟨(R u39 Z2039 39),Z6572,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R Z2809 u56 56)⟩,⟨⟨Z465,Z4765,Z465,Z465⟩,⟨(R Z1462 u76 76),Z5860,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2235,Z6808,Z2235,Z2235⟩,Z3028⟩,⟨⟨Z776,(R (R (R (R Z4962 u12 12) u56 56) u76 76) u120 120),Z776,Z776⟩,⟨Z1606,Z6114,Z1606,Z1606⟩,⟨(R u109 Z2357 109),Z7145,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3521,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1144 u88 88),Z5137,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1868,Z6412,Z1868,Z1868⟩,⟨(R u113 Z2605 113),Z7797,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u39 Z318 39),Z3810,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1352,Z5608,Z1352,Z1352⟩,⟨(R u45 Z2084 45),Z6608,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z509 u76 76),(R (R Z4855 u56 56) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1492 93),Z5978,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2259,Z6850,Z2259,Z2259⟩,Z3048⟩,⟨⟨Z883,(R (R Z4985 u12 12) u76 76),Z883,Z883⟩,⟨Z1756,Z6152,Z1756,Z1756⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7378,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3327,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R (R (R Z5008 u12 12) u56 56) u76 76) u120 120),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1818,Z6220,Z1818,Z1818⟩,⟨(R u49 Z2492 49),Z7533,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3639,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),(R (R Z5231 u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1962,Z6504,Z1962,Z1962⟩,(R u113 Z2708 113)⟩,⟨⟨(R u24 Z359 24),Z3874,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1396,Z5759,Z1396,Z1396⟩,⟨Z2173,Z6668,Z2173,Z2173⟩,Z2979⟩,⟨⟨(R Z562 u76 76),(R (R Z4910 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1528 93),Z6022,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2302 45),Z7009,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u128 Z3084 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3384,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1005 20),(R (R Z5027 u12 12) u76 76),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1834,Z6278,Z1834,Z1834⟩,⟨(R u49 Z2528 49),Z7559,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,Z3708,Z270,Z270⟩,⟨(R u93 Z1281 93),Z5475,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1987 39),Z6540,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2779⟩,⟨⟨Z406,(R (R Z4739 u12 12) u76 76),Z406,Z406⟩,⟨(R u20 Z1418 20),(R (R Z5812 u56 56) u120 120),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2199,Z6735,Z2199,Z2199⟩,Z2999⟩,⟨⟨(R u80 Z709 80),(R (R (R (R Z4933 u12 12) u56 56) u76 76) u120 120),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1568 29),Z6072,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2326 109),Z7088,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3463,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1101,(R (R (R (R Z5052 u12 12) u56 56) u76 76) u120 120),Z1101,Z1101⟩,⟨Z1856,Z6374,Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z7733,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z293,Z3763,Z293,Z293⟩,⟨Z1335,Z5539,Z1335,Z1335⟩,⟨(R Z2056 u56 56),Z6580,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R Z2835 u120 120)⟩,⟨⟨(R Z481 u12 12),Z4803,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1468 29),Z5875,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2239,Z6815,Z2239,Z2239⟩,Z3033⟩,⟨⟨(R u80 Z811 80),(R (R Z4966 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6126,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2363 109),Z7165,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3228⟩⟩,⟨⟨⟨Z139,Z3568,Z139,Z139⟩,⟨Z1148,Z5155,Z1148,Z1148⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6420,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2615 113),Z7810,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z329,Z3817,Z329,Z329⟩,⟨Z1356,(R (R Z5621 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u109 Z2115 109),Z6620,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2947⟩,⟨⟨Z524,Z4870,Z524,Z524⟩,⟨(R u93 Z1496 93),Z5990,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2269,Z6861,Z2269,Z2269⟩,Z3052⟩,⟨⟨Z927,(R (R Z4990 u12 12) u76 76),Z927,Z927⟩,⟨(R Z1761 u97 97),Z6178,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u109 Z2421 109),Z7493,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z992 20),(R (R Z5012 u12 12) u76 76),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1822,Z6244,Z1822,Z1822⟩,⟨(R u113 Z2506 113),Z7537,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3647,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1203 24),(R (R Z5308 u56 56) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1967,Z6512,Z1967,Z1967⟩,Z2731⟩,⟨⟨(R u24 Z372 24),Z3879,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1403,Z5772,Z1403,Z1403⟩,⟨Z2180,Z6680,Z2180,Z2180⟩,Z2985⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4915 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),Z6036,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2314 109),Z7017,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3088⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1009 20),(R (R (R (R Z5038 u12 12) u56 56) u76 76) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1838,Z6350,Z1838,Z1838⟩,⟨(R u113 Z2549 113),Z7582,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z281,Z3726,Z281,Z281⟩,⟨(R u93 Z1293 93),Z5479,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1998 39),Z6548,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R Z2783 u120 120)⟩,⟨⟨(R u1 Z420 1),(R (R Z4744 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1426,Z5840,Z1426,Z1426⟩,⟨Z2219,Z6756,Z2219,Z2219⟩,Z3009⟩,⟨⟨Z724,(R (R Z4952 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1582 93),Z6080,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2332 45),Z7092,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1111 24),(R (R Z5056 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1860,Z6382,Z1860,Z1860⟩,⟨(R u49 Z2586 49),Z7742,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z297,Z3769,Z297,Z297⟩,⟨Z1342,Z5552,Z1342,Z1342⟩,⟨Z2074,Z6588,Z2074,Z2074⟩,(R Z2839 u103 103)⟩,⟨⟨Z495,Z4816,Z495,Z495⟩,⟨(R u93 Z1484 93),Z5958,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2243,Z6832,Z2243,Z2243⟩,Z3038⟩,⟨⟨(R u80 Z818 80),(R (R Z4973 u12 12) u76 76),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R Z1735 u33 33),Z6136,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2382,Z7269,Z2382,Z2382⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3595,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1160,(R (R Z5174 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1924,Z6428,Z1924,Z1924⟩,⟨Z2628,Z7846,Z2628,Z2628⟩⟩,⟨⟨Z340,Z3843,Z340,Z340⟩,⟨Z1360,(R (R Z5668 u56 56) u120 120),Z1360,Z1360⟩,⟨(R Z2133 u97 97),Z6634,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2959⟩,⟨⟨(R Z537 u12 12),(R (R Z4890 u56 56) u120 120),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1500,Z5998,Z1500,Z1500⟩,⟨Z2274,Z6887,Z2274,Z2274⟩,Z3060⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z4995 u12 12) u76 76),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u39 Z1770 39),Z6190,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2456 u64 64),Z7498,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3352,Z35,Z35⟩,⟨(R u24 (R u20 Z996 20) 24),(R (R (R (R Z5017 u12 12) u56 56) u76 76) u120 120),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1826,Z6258,Z1826,Z1826⟩,⟨(R u113 Z2512 113),Z7542,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z256,Z3675,Z256,Z256⟩,⟨(R u24 Z1209 24),(R (R Z5427 u56 56) u120 120),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1973,Z6520,Z1973,Z1973⟩,Z2754⟩,⟨⟨(R u80 Z384 80),Z3884,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1408,(R (R Z5784 u56 56) u120 120),Z1408,Z1408⟩,⟨Z2185,Z6692,Z2185,Z2185⟩,Z2989⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4920 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z6050,Z1553,Z1553⟩,⟨(R u109 Z2318 109),Z7045,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3092⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3430,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,Z6362,Z1848,Z1848⟩,⟨(R u113 Z2553 113),Z7612,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z285,Z3733,Z285,Z285⟩,⟨Z1310,Z5508,Z1310,Z1310⟩,⟨Z2030,Z6556,Z2030,Z2030⟩,(R u39 Z2801 39)⟩,⟨⟨(R u65 Z446 65),(R (R Z4749 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1443,(R (R Z5848 u56 56) u120 120),Z1443,Z1443⟩,⟨Z2225,Z6799,Z2225,Z2225⟩,Z3023⟩,⟨⟨(R u80 Z756 80),(R (R Z4956 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1592 93),Z6090,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2337 45),Z7120,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3503,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1139,(R (R Z5098 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1864,Z6396,Z1864,Z1864⟩,⟨(R u49 Z2591 49),Z7770,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z308,Z3794,Z308,Z308⟩,⟨Z1347,(R (R Z5573 u56 56) u120 120),Z1347,Z1347⟩,⟨(R (R Z2080 u103 103) u120 120),Z6596,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u113 Z2921 113)⟩,⟨⟨Z505,Z4837,Z505,Z505⟩,⟨(R u93 Z1488 93),Z5966,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2250,Z6841,Z2250,Z2250⟩,Z3044⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z4978 u12 12) u76 76),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨Z1750,Z6144,Z1750,Z1750⟩,⟨(R u45 Z2386 45),Z7313,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3616,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1186,Z5181,Z1186,Z1186⟩,⟨Z1943,Z6438,Z1943,Z1943⟩,Z2668⟩,⟨⟨(R Z349 u103 103),Z3854,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1376,(R (R Z5721 u56 56) u120 120),Z1376,Z1376⟩,⟨Z2146,Z6648,Z2146,Z2146⟩,Z2967⟩,⟨⟨Z554,(R (R Z4899 u56 56) u120 120),Z554,Z554⟩,⟨(R u29 Z1504 29),Z6006,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2290 u76 76),Z6925,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3067⟩,⟨⟨Z936,(R (R Z4999 u12 12) u76 76),Z936,Z936⟩,⟨Z1799,Z6200,Z1799,Z1799⟩,⟨(R (R Z2460 u16 16) u64 64),Z7516,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5005 u12 12) u76 76),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6214,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7529,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3633,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,Z5216,Z1193,Z1193⟩,⟨Z1956,Z6498,Z1956,Z1956⟩,(R (R Z2679 u84 84) u120 120)⟩,⟨⟨Z354,Z3866,Z354,Z354⟩,⟨Z1391,Z5752,Z1391,Z1391⟩,⟨Z2156,Z6662,Z2156,Z2156⟩,Z2975⟩,⟨⟨(R Z559 u76 76),(R (R Z4906 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1509 29),Z6016,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2297 45),Z6984,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3080⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R (R Z5023 u12 12) u76 76),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1831,Z6272,Z1831,Z1831⟩,⟨(R u49 Z2524 49),Z7550,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z267,Z3691,Z267,Z267⟩,⟨(R (R u24 Z1225 24) u56 56),Z5467,(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨(R u39 Z1983 39),Z6534,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2770⟩,⟨⟨(R u80 Z394 80),(R (R Z4736 u12 12) u76 76),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1413,Z5801,Z1413,Z1413⟩,⟨Z2191,Z6723,Z2191,Z2191⟩,Z2994⟩,⟨⟨(R Z694 u16 16),(R (R Z4928 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1565 29),Z6066,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2323 109),Z7085,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3458,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1091 u81 81),(R (R (R (R Z5047 u12 12) u56 56) u76 76) u120 120),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1853,Z6368,Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z7709,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z290,Z3759,Z290,Z290⟩,⟨Z1330,Z5532,Z1330,Z1330⟩,⟨Z2041,Z6574,Z2041,Z2041⟩,Z2828⟩,⟨⟨Z466,Z4767,Z466,Z466⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5863 u56 56) u120 120),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2236,Z6810,Z2236,Z2236⟩,Z3029⟩,⟨⟨(R u80 Z805 80),(R (R Z4963 u12 12) u76 76),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6116,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2360 109),Z7146,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3551,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),(R (R Z5144 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1869,Z6414,Z1869,Z1869⟩,⟨(R u113 Z2612 113),Z7800,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3811,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1353,Z5610,Z1353,Z1353⟩,⟨(R u45 Z2090 45),Z6610,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u113 Z2939 113)⟩,⟨⟨Z510,Z4859,Z510,Z510⟩,⟨(R u93 Z1493 93),Z5980,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2263,Z6856,Z2263,Z2263⟩,Z3049⟩,⟨⟨(R u20 Z894 20),(R (R (R (R Z4987 u12 12) u56 56) u76 76) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1757,Z6154,Z1757,Z1757⟩,⟨(R u45 Z2398 45),Z7390,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3331,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z988 u81 81),(R (R Z5009 u12 12) u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1819,Z6224,Z1819,Z1819⟩,⟨(R u49 Z2496 49),Z7534,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3642,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),Z5283,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1963,Z6506,Z1963,Z1963⟩,(R u113 Z2713 113)⟩,⟨⟨(R u24 Z363 24),Z3875,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1400,Z5768,Z1400,Z1400⟩,⟨Z2176,Z6674,Z2176,Z2176⟩,Z2982⟩,⟨⟨(R Z563 u76 76),(R (R Z4911 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1530 93),Z6024,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2303 45),Z7011,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 Z3085 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3385,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R (R Z5028 u12 12) u76 76),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1835,Z6280,Z1835,Z1835⟩,⟨(R u49 Z2529 49),Z7578,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z275,Z3715,Z275,Z275⟩,⟨(R u93 Z1286 93),Z5476,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1990 39),Z6542,(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z2780⟩,⟨⟨(R u1 Z408 1),(R (R Z4740 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1420,(R (R Z5813 u56 56) u120 120),Z1420,Z1420⟩,⟨Z2205,Z6740,Z2205,Z2205⟩,Z3002⟩,⟨⟨(R u80 Z712 80),(R (R Z4934 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1569 29),Z6074,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2328 109),Z7089,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1107 24),(R (R (R (R Z5053 u12 12) u56 56) u76 76) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1857,Z6376,Z1857,Z1857⟩,⟨(R u49 Z2577 49),Z7734,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z294,Z3764,Z294,Z294⟩,⟨Z1336,Z5540,Z1336,Z1336⟩,⟨Z2067,Z6582,Z2067,Z2067⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R Z483 u12 12),Z4804,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1473 29),Z5919,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2240,Z6829,Z2240,Z2240⟩,Z3034⟩,⟨⟨(R u80 Z812 80),(R (R Z4968 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1712,Z6130,Z1712,Z1712⟩,⟨(R u109 Z2364 109),Z7206,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨(R u24 Z1154 24),Z5158,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1905 109),Z6422,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),Z7825,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z331,Z3818,Z331,Z331⟩,⟨Z1357,Z5623,Z1357,Z1357⟩,⟨(R u109 Z2116 109),Z6624,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2952⟩,⟨⟨Z531,(R (R Z4872 u56 56) u120 120),Z531,Z531⟩,⟨(R u93 Z1497 93),Z5992,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2270,Z6863,Z2270,Z2270⟩,Z3054⟩,⟨⟨Z928,(R (R Z4991 u12 12) u76 76),Z928,Z928⟩,⟨(R Z1762 u97 97),Z6180,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u109 Z2424 109),Z7494,(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R u128 (R Z3311 u120 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z993 20),(R (R Z5014 u12 12) u76 76),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1823,Z6250,Z1823,Z1823⟩,⟨(R u113 Z2507 113),Z7539,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z244,Z3649,Z244,Z244⟩,⟨(R u24 Z1204 24),(R (R Z5309 u56 56) u120 120),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1969,Z6514,Z1969,Z1969⟩,Z2734⟩,⟨⟨(R Z375 u16 16),Z3880,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1404,(R (R Z5775 u56 56) u120 120),Z1404,Z1404⟩,⟨Z2182,Z6682,Z2182,Z2182⟩,Z2986⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R (R Z4917 u12 12) u56 56) u76 76) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),Z6038,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2315 109),Z7020,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3089 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3422,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1013 20),(R (R Z5039 u12 12) u76 76),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1845,Z6352,Z1845,Z1845⟩,⟨(R u113 Z2550 113),Z7589,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z282,Z3729,Z282,Z282⟩,⟨(R u93 Z1299 93),Z5480,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1999 39),Z6550,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R Z2784 u120 120)⟩,⟨⟨(R u65 Z434 65),(R (R Z4745 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1428 20),Z5841,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2222,Z6773,Z2222,Z2222⟩,Z3011⟩,⟨⟨(R Z747 u16 16),(R (R Z4953 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1583 93),Z6082,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2333 45),Z7093,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3498,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1127,(R (R Z5069 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1861,Z6384,Z1861,Z1861⟩,⟨(R u49 Z2587 49),Z7748,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z298,Z3773,Z298,Z298⟩,⟨Z1343,(R (R Z5555 u56 56) u120 120),Z1343,Z1343⟩,⟨(R (R Z2077 u103 103) u120 120),Z6590,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z2893⟩,⟨⟨Z502,(R (R Z4822 u56 56) u120 120),Z502,Z502⟩,⟨(R u93 Z1485 93),Z5960,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2245,Z6833,Z2245,Z2245⟩,Z3041⟩,⟨⟨(R u80 Z819 80),(R (R (R (R Z4975 u12 12) u56 56) u76 76) u120 120),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1736 u33 33),Z6138,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u45 Z2383 45),Z7285,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 Z3245 128)⟩⟩,⟨⟨⟨Z174,Z3613,Z174,Z174⟩,⟨Z1164,Z5176,Z1164,Z1164⟩,⟨Z1936,Z6430,Z1936,Z1936⟩,(R u20 Z2648 20)⟩,⟨⟨Z343,Z3848,Z343,Z343⟩,⟨Z1368,(R (R Z5689 u56 56) u120 120),Z1368,Z1368⟩,⟨Z2136,Z6636,Z2136,Z2136⟩,Z2962⟩,⟨⟨Z538,Z4892,Z538,Z538⟩,⟨(R u29 Z1501 29),Z6000,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2276,Z6893,Z2276,Z2276⟩,Z3061⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z4996 u12 12) u76 76),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u39 Z1782 39),Z6192,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R Z2457 u16 16),Z7513,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u128 (R Z3315 u120 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3355,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z997 20),(R (R Z5018 u12 12) u76 76),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1827,Z6260,Z1827,Z1827⟩,⟨(R u113 Z2515 113),Z7543,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,Z3680,Z261,Z261⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5436,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z1974,Z6522,Z1974,Z1974⟩,(R Z2755 u56 56)⟩,⟨⟨Z386,Z3885,Z386,Z386⟩,⟨Z1409,(R (R Z5785 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2186,Z6696,Z2186,Z2186⟩,Z2990⟩,⟨⟨Z671,(R (R Z4922 u12 12) u76 76),Z671,Z671⟩,⟨(R u29 Z1554 29),Z6052,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2319 109),Z7054,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3093⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),(R (R (R (R Z5043 u12 12) u56 56) u76 76) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1849,Z6364,Z1849,Z1849⟩,⟨(R u113 Z2554 113),Z7620,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z286,Z3735,Z286,Z286⟩,⟨Z1323,Z5510,Z1323,Z1323⟩,⟨(R u39 Z2032 39),Z6560,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u39 Z2803 39)⟩,⟨⟨(R u65 Z447 65),(R (R Z4750 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1446,(R (R Z5849 u56 56) u120 120),Z1446,Z1446⟩,⟨Z2229,Z6800,Z2229,Z2229⟩,Z3024⟩,⟨⟨(R u80 Z757 80),(R (R Z4957 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1593 93),Z6092,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2338 45),Z7121,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,Z5117,Z1140,Z1140⟩,⟨Z1865,Z6406,Z1865,Z1865⟩,⟨(R u113 Z2602 113),Z7776,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3795,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1348,(R (R Z5583 u56 56) u120 120),Z1348,Z1348⟩,⟨(R (R Z2081 u103 103) u120 120),Z6602,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z506 u76 76),(R (R Z4845 u56 56) u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1489 93),Z5968,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2253,Z6842,Z2253,Z2253⟩,Z3045⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4979 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1751,Z6146,Z1751,Z1751⟩,⟨(R u45 Z2394 45),Z7318,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3618,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1187,(R (R Z5189 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1945,Z6440,Z1945,Z1945⟩,(R Z2675 u120 120)⟩,⟨⟨(R Z350 u103 103),Z3855,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1380,(R (R Z5734 u56 56) u120 120),Z1380,Z1380⟩,⟨Z2147,Z6654,Z2147,Z2147⟩,Z2969⟩,⟨⟨Z555,(R (R Z4900 u56 56) u120 120),Z555,Z555⟩,⟨(R u29 Z1505 29),Z6008,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2291 u76 76),Z6950,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3068⟩,⟨⟨(R Z962 u17 17),(R (R Z5000 u12 12) u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1800,Z6204,Z1800,Z1800⟩,⟨(R (R Z2461 u16 16) u64 64),Z7522,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5006 u12 12) u76 76),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1815 u97 97),Z6216,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7531,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R u1 Z201 1),Z3635,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1195 u88 88),Z5220,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1957,Z6500,Z1957,Z1957⟩,(R (R Z2680 u84 84) u120 120)⟩,⟨⟨(R u24 Z356 24),Z3868,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1394,Z5754,Z1394,Z1394⟩,⟨Z2159,Z6664,Z2159,Z2159⟩,Z2976⟩,⟨⟨(R Z560 u76 76),(R (R Z4907 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1510 29),Z6018,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2298 45),Z6985,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3082⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3378,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R (R (R (R Z5025 u12 12) u56 56) u76 76) u120 120),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1832,Z6274,Z1832,Z1832⟩,⟨(R u49 Z2525 49),Z7553,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z268,Z3704,Z268,Z268⟩,⟨Z1254,(R (R Z5469 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u39 Z1984 39),Z6536,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2777⟩,⟨⟨(R u80 Z397 80),(R (R Z4737 u12 12) u76 76),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1414,(R (R Z5803 u56 56) u120 120),Z1414,Z1414⟩,⟨Z2197,Z6724,Z2197,Z2197⟩,Z2996⟩,⟨⟨(R Z695 u16 16),(R (R Z4930 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1566 29),Z6068,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2324 109),Z7086,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3098⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,(R (R Z5048 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1854,Z6370,Z1854,Z1854⟩,⟨Z2574,Z7712,Z2574,Z2574⟩⟩,⟨⟨Z291,Z3760,Z291,Z291⟩,⟨Z1331,Z5533,Z1331,Z1331⟩,⟨Z2045,Z6576,Z2045,Z2045⟩,Z2831⟩,⟨⟨Z476,Z4778,Z476,Z476⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5870 u56 56) u120 120),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2237,Z6811,Z2237,Z2237⟩,Z3031⟩,⟨⟨(R u80 Z806 80),(R (R Z4964 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6118,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2361 109),Z7149,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1146,Z5148,Z1146,Z1146⟩,⟨Z1870,Z6416,Z1870,Z1870⟩,⟨(R u113 Z2613 113),Z7801,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z321,Z3813,Z321,Z321⟩,⟨Z1354,(R (R Z5613 u56 56) u120 120),Z1354,Z1354⟩,⟨(R Z2107 u33 33),Z6612,(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2942⟩,⟨⟨(R Z511 u76 76),(R (R Z4864 u56 56) u120 120),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1494 93),Z5986,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2266 u12 12),Z6857,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3050⟩,⟨⟨(R Z908 u17 17),(R (R Z4988 u12 12) u76 76),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1759 u97 97),Z6156,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u109 Z2409 109),Z7490,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u128 Z3303 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u20 Z990 20) 24),(R (R Z5010 u12 12) u76 76),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1820,Z6238,Z1820,Z1820⟩,⟨(R u49 Z2499 49),Z7535,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1199 u88 88),Z5302,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1964,Z6508,Z1964,Z1964⟩,(R u113 Z2714 113)⟩,⟨⟨(R u24 Z365 24),Z3877,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1401,(R (R Z5770 u56 56) u120 120),Z1401,Z1401⟩,⟨Z2177,Z6676,Z2177,Z2177⟩,Z2983⟩,⟨⟨Z618,(R (R Z4912 u12 12) u76 76),Z618,Z618⟩,⟨(R u93 Z1531 93),Z6030,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2312 45),Z7013,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3086⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3399,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),(R (R Z5036 u12 12) u76 76),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1836,Z6284,Z1836,Z1836⟩,⟨(R u49 Z2530 49),Z7580,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z276,Z3719,Z276,Z276⟩,⟨(R u93 Z1287 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1993 39),Z6544,(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R Z2781 u120 120)⟩,⟨⟨(R u1 Z414 1),(R (R Z4741 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 Z1422 20),Z5815,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2209,Z6741,Z2209,Z2209⟩,Z3005⟩,⟨⟨Z714,(R (R Z4935 u12 12) u76 76),Z714,Z714⟩,⟨(R u93 Z1580 93),Z6076,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2330 45),Z7090,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3488,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1108 24),(R (R Z5054 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1858,Z6378,Z1858,Z1858⟩,⟨(R u49 Z2578 49),Z7735,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z295,Z3765,Z295,Z295⟩,⟨Z1337,Z5545,Z1337,Z1337⟩,⟨Z2069,Z6584,Z2069,Z2069⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z491,(R (R Z4809 u56 56) u120 120),Z491,Z491⟩,⟨(R u29 Z1476 29),Z5954,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2241,Z6830,Z2241,Z2241⟩,Z3035⟩,⟨⟨(R u80 Z813 80),(R (R Z4970 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1733 u33 33),Z6132,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u109 Z2365 109),Z7207,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3589,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u24 Z1155 24),Z5163,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z1906 109),Z6424,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),Z7835,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z332,Z3823,Z332,Z332⟩,⟨Z1358,Z5640,Z1358,Z1358⟩,⟨(R u109 Z2121 109),Z6630,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2953⟩,⟨⟨(R Z534 u12 12),Z4883,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1498 93),Z5994,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2271,Z6871,Z2271,Z2271⟩,Z3055⟩,⟨⟨Z929,(R (R Z4992 u12 12) u76 76),Z929,Z929⟩,⟨(R Z1763 u97 97),Z6182,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2435,Z7495,Z2435,Z2435⟩,(R u128 (R Z3312 u120 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3341,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u20 Z994 20) 24),(R (R Z5015 u12 12) u76 76),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1824,Z6252,Z1824,Z1824⟩,⟨(R u113 Z2508 113),Z7540,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z247,Z3651,Z247,Z247⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5312,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1971,Z6516,Z1971,Z1971⟩,Z2742⟩,⟨⟨Z380,Z3881,Z380,Z380⟩,⟨Z1406,(R (R Z5779 u56 56) u120 120),Z1406,Z1406⟩,⟨Z2183,Z6684,Z2183,Z2183⟩,Z2987⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4918 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1535 93),Z6046,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2316 109),Z7029,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3090 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3424,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,(R (R Z5040 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1846,Z6358,Z1846,Z1846⟩,⟨(R u113 Z2551 113),Z7605,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z283,Z3730,Z283,Z283⟩,⟨(R Z1304 u81 81),Z5493,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z2001 39),Z6552,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R Z2786 u120 120)⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z4747 u12 12) u56 56) u76 76) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1431 20),Z5842,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2223,Z6795,Z2223,Z2223⟩,Z3018⟩,⟨⟨(R Z748 u16 16),(R (R Z4954 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),Z6084,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2335 45),Z7099,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3500,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,Z5071,Z1128,Z1128⟩,⟨Z1862,Z6386,Z1862,Z1862⟩,⟨(R u49 Z2589 49),Z7761,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z299,Z3774,Z299,Z299⟩,⟨Z1344,Z5566,Z1344,Z1344⟩,⟨(R Z2078 u103 103),Z6592,(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u49 Z2895 49)⟩,⟨⟨Z503,Z4824,Z503,Z503⟩,⟨(R u93 Z1486 93),Z5962,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2247,Z6839,Z2247,Z2247⟩,Z3042⟩,⟨⟨(R u80 Z823 80),(R (R Z4976 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1737 u33 33),Z6140,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7311,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3263⟩⟩,⟨⟨⟨Z180,Z3614,Z180,Z180⟩,⟨Z1165,Z5177,Z1165,Z1165⟩,⟨Z1937,Z6434,Z1937,Z1937⟩,(R Z2649 u56 56)⟩,⟨⟨Z347,Z3850,Z347,Z347⟩,⟨Z1369,Z5707,Z1369,Z1369⟩,⟨Z2138,Z6640,Z2138,Z2138⟩,Z2964⟩,⟨⟨Z550,(R (R Z4894 u56 56) u120 120),Z550,Z550⟩,⟨(R u29 Z1502 29),Z6002,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2280,Z6894,Z2280,Z2280⟩,Z3062⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z4997 u12 12) u76 76),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u39 Z1783 39),Z6196,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7514,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u128 (R Z3316 u120 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3359,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z998 20),(R (R Z5019 u12 12) u76 76),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1828,Z6264,Z1828,Z1828⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7544,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z262,Z3684,Z262,Z262⟩,⟨(R u24 (R u20 Z1213 20) 24),Z5441,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z1975,Z6524,Z1975,Z1975⟩,(R Z2757 u56 56)⟩,⟨⟨(R u80 Z388 80),Z3886,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1410,(R (R Z5798 u56 56) u120 120),Z1410,Z1410⟩,⟨Z2187,Z6704,Z2187,Z2187⟩,Z2991⟩,⟨⟨Z688,(R (R Z4925 u12 12) u76 76),Z688,Z688⟩,⟨(R u29 Z1555 29),Z6058,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2320 109),Z7060,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3094⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),(R (R Z5044 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,Z6365,Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z7625,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z287,Z3739,Z287,Z287⟩,⟨Z1327,Z5519,Z1327,Z1327⟩,⟨(R u39 Z2034 39),Z6564,(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u39 Z2804 39)⟩,⟨⟨Z455,Z4756,Z455,Z455⟩,⟨Z1452,Z5851,Z1452,Z1452⟩,⟨Z2230,Z6803,Z2230,Z2230⟩,Z3025⟩,⟨⟨(R u80 Z758 80),(R (R Z4959 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1594 93),Z6096,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2339 45),Z7129,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),(R (R Z5134 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1866,Z6408,Z1866,Z1866⟩,⟨(R u113 Z2603 113),Z7778,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3797,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1349,Z5599,Z1349,Z1349⟩,⟨(R Z2082 u120 120),Z6604,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z507 u76 76),Z4849,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1490 93),Z5974,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2254,Z6848,Z2254,Z2254⟩,Z3046⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4980 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1754,Z6148,Z1754,Z1754⟩,⟨(R u45 Z2395 45),Z7370,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3619,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1190,Z5190,Z1190,Z1190⟩,⟨Z1948,Z6444,Z1948,Z1948⟩,(R (R Z2676 u84 84) u120 120)⟩,⟨⟨(R Z351 u103 103),Z3856,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1381,Z5736,Z1381,Z1381⟩,⟨Z2150,Z6656,Z2150,Z2150⟩,Z2970⟩,⟨⟨Z556,Z4901,Z556,Z556⟩,⟨(R u29 Z1506 29),Z6010,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2292 u76 76),Z6951,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3072⟩,⟨⟨Z979,(R (R Z5001 u12 12) u76 76),Z979,Z979⟩,⟨Z1811,Z6208,Z1811,Z1811⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7523,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3326,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5007 u12 12) u76 76),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6218,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2490 49),Z7532,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3637,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1196 u88 88),Z5225,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1960,Z6502,Z1960,Z1960⟩,(R u49 Z2682 49)⟩,⟨⟨Z357,Z3873,Z357,Z357⟩,⟨Z1395,(R (R Z5757 u56 56) u120 120),Z1395,Z1395⟩,⟨Z2171,Z6666,Z2171,Z2171⟩,Z2978⟩,⟨⟨(R Z561 u76 76),(R (R Z4909 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1527 93),Z6020,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2299 45),Z6993,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3083 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3382,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1003 20),(R (R Z5026 u12 12) u76 76),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1833,Z6276,Z1833,Z1833⟩,⟨(R u49 Z2527 49),Z7554,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z269,Z3706,Z269,Z269⟩,⟨(R u29 Z1255 29),Z5474,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1986 39),Z6538,(R u39 Z1986 39),(R u39 Z1986 39)⟩,Z2778⟩,⟨⟨(R Z402 u88 88),(R (R Z4738 u12 12) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1417,(R (R Z5811 u56 56) u120 120),Z1417,Z1417⟩,⟨Z2198,Z6725,Z2198,Z2198⟩,Z2997⟩,⟨⟨(R u80 Z708 80),(R (R Z4932 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1567 29),Z6070,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2325 109),Z7087,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3102⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3462,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1098 24),(R (R (R (R Z5051 u12 12) u56 56) u76 76) u120 120),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1855,Z6372,Z1855,Z1855⟩,⟨Z2575,Z7725,Z2575,Z2575⟩⟩,⟨⟨Z292,Z3762,Z292,Z292⟩,⟨Z1333,Z5535,Z1333,Z1333⟩,⟨Z2048,Z6578,Z2048,Z2048⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z478,Z4783,Z478,Z478⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5871 u56 56) u120 120),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2238,Z6812,Z2238,Z2238⟩,Z3032⟩,⟨⟨(R u80 Z807 80),(R (R Z4965 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1644 80),Z6120,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2362 109),Z7154,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1147 u88 88),Z5154,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1871,Z6418,Z1871,Z1871⟩,⟨(R u113 Z2614 113),Z7805,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z328,Z3816,Z328,Z328⟩,⟨Z1355,Z5615,Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z6616,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2946⟩,⟨⟨Z512,Z4866,Z512,Z512⟩,⟨(R u93 Z1495 93),Z5988,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2268 u12 12),Z6860,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3051⟩,⟨⟨Z926,(R (R Z4989 u12 12) u76 76),Z926,Z926⟩,⟨(R Z1760 u97 97),Z6160,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u109 Z2420 109),Z7492,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z991 20),(R (R Z5011 u12 12) u76 76),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1821,Z6242,Z1821,Z1821⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7536,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3645,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1200,(R (R Z5307 u56 56) u120 120),Z1200,Z1200⟩,⟨Z1966,Z6510,Z1966,Z1966⟩,(R u113 Z2719 113)⟩,⟨⟨(R u24 Z369 24),Z3878,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1402,Z5771,Z1402,Z1402⟩,⟨Z2178,Z6678,Z2178,Z2178⟩,Z2984⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4914 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z6034,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2313 109),Z7014,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3087⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3413,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R (R Z5037 u12 12) u76 76),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1837,Z6288,Z1837,Z1837⟩,⟨(R u49 Z2532 49),Z7581,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z277,Z3725,Z277,Z277⟩,⟨(R u93 Z1292 93),Z5478,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1996 39),Z6546,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z2782 u120 120)⟩,⟨⟨(R u1 Z415 1),(R (R Z4742 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1424 20),(R (R Z5839 u56 56) u120 120),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2212,Z6742,Z2212,Z2212⟩,Z3006⟩,⟨⟨Z722,(R (R Z4936 u12 12) u76 76),Z722,Z722⟩,⟨(R u93 Z1581 93),Z6078,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2331 45),Z7091,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3491,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1109 24),(R (R Z5055 u12 12) u76 76),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1859,Z6380,Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z7741,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z296,Z3767,Z296,Z296⟩,⟨Z1341,(R (R Z5547 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2071,Z6586,Z2071,Z2071⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z492,Z4811,Z492,Z492⟩,⟨(R u29 Z1483 29),Z5956,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2242,Z6831,Z2242,Z2242⟩,Z3037⟩,⟨⟨(R u80 Z817 80),(R (R Z4972 u12 12) u76 76),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R Z1734 u33 33),Z6134,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2381,Z7265,Z2381,Z2381⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3591,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u24 Z1158 24),Z5164,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6426,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2626,Z7844,Z2626,Z2626⟩⟩,⟨⟨Z334,Z3830,Z334,Z334⟩,⟨Z1359,Z5652,Z1359,Z1359⟩,⟨(R u109 Z2122 109),Z6632,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2958⟩,⟨⟨(R Z536 u12 12),Z4888,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1499 93),Z5996,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2273,Z6876,Z2273,Z2273⟩,Z3056⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z4993 u12 12) u76 76),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1765,Z6184,Z1765,Z1765⟩,⟨Z2446,Z7497,Z2446,Z2446⟩,(R u128 Z3313 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3351,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u24 (R u20 Z995 20) 24),(R (R Z5016 u12 12) u76 76),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1825,Z6256,Z1825,Z1825⟩,⟨(R u113 Z2511 113),Z7541,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z255,Z3672,Z255,Z255⟩,⟨(R u24 (R u20 Z1207 20) 24),Z5422,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z1972,Z6518,Z1972,Z1972⟩,Z2751⟩,⟨⟨(R u80 Z381 80),Z3882,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1407,(R (R Z5783 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2184,Z6690,Z2184,Z2184⟩,Z2988⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4919 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1536 93),Z6048,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2317 109),Z7039,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 Z3091 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3427,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1065 u17 17),(R (R Z5041 u12 12) u76 76),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1847,Z6360,Z1847,Z1847⟩,⟨(R u113 Z2552 113),Z7606,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z284,Z3732,Z284,Z284⟩,⟨Z1307,Z5506,Z1307,Z1307⟩,⟨(R u39 Z2002 39),Z6554,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2787⟩,⟨⟨(R u65 Z441 65),(R (R Z4748 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1440,(R (R Z5847 u56 56) u120 120),Z1440,Z1440⟩,⟨Z2224,Z6798,Z2224,Z2224⟩,Z3022⟩,⟨⟨(R u80 Z755 80),(R (R Z4955 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1591 93),Z6086,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2336 45),Z7101,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3501,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1138,Z5093,Z1138,Z1138⟩,⟨Z1863,Z6394,Z1863,Z1863⟩,⟨(R u49 Z2590 49),Z7769,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨Z1345,(R (R Z5568 u56 56) u120 120),Z1345,Z1345⟩,⟨(R (R Z2079 u103 103) u120 120),Z6594,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u49 Z2907 49)⟩,⟨⟨Z504,Z4827,Z504,Z504⟩,⟨(R u93 Z1487 93),Z5964,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2248,Z6840,Z2248,Z2248⟩,Z3043⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R Z4977 u12 12) u76 76),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1749,Z6142,Z1749,Z1749⟩,⟨(R u45 Z2385 45),Z7312,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3615,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1167,Z5180,Z1167,Z1167⟩,⟨Z1940,Z6436,Z1940,Z1940⟩,Z2662⟩,⟨⟨(R Z348 u103 103),Z3852,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1370,(R (R Z5713 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2145,Z6644,Z2145,Z2145⟩,Z2965⟩,⟨⟨Z551,(R (R Z4898 u56 56) u120 120),Z551,Z551⟩,⟨(R u29 Z1503 29),Z6004,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2282,Z6909,Z2282,Z2282⟩,Z3066⟩,⟨⟨(R Z934 u81 81),(R (R (R (R Z4998 u12 12) u56 56) u76 76) u120 120),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1789 u33 33),Z6198,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7515,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3372,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z999 20),(R (R Z5020 u12 12) u76 76),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1829,Z6268,Z1829,Z1829⟩,⟨Z2522,Z7546,Z2522,Z2522⟩⟩,⟨⟨Z263,Z3689,Z263,Z263⟩,⟨(R u24 Z1215 24),Z5453,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1976,Z6526,Z1976,Z1976⟩,Z2768⟩,⟨⟨(R u80 Z390 80),(R (R Z4733 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1411,Z5799,Z1411,Z1411⟩,⟨Z2188,Z6713,Z2188,Z2188⟩,Z2992⟩,⟨⟨Z689,(R (R Z4926 u12 12) u76 76),Z689,Z689⟩,⟨(R u29 Z1556 29),Z6062,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2321 109),Z7082,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3095 128)⟩⟩,⟨⟨⟨Z88,Z3454,Z88,Z88⟩,⟨(R u93 Z1082 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,Z6366,Z1851,Z1851⟩,⟨(R u113 Z2556 113),Z7705,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z288,Z3756,Z288,Z288⟩,⟨Z1328,Z5526,Z1328,Z1328⟩,⟨(R u39 Z2035 39),Z6570,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u39 Z2807 39)⟩,⟨⟨Z459,Z4757,Z459,Z459⟩,⟨(R (R Z1460 u76 76) u84 84),Z5852,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2232,Z6807,Z2232,Z2232⟩,Z3026⟩,⟨⟨(R u80 Z759 80),(R (R Z4960 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1595 93),Z6106,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2356 109),Z7138,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3512,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),Z5136,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1867,Z6410,Z1867,Z1867⟩,⟨(R u113 Z2604 113),Z7789,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3799,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1350,Z5607,Z1350,Z1350⟩,⟨Z2083,Z6606,Z2083,Z2083⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z508 u76 76),Z4852,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1491 93),Z5976,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2256,Z6849,Z2256,Z2256⟩,Z3047⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R (R Z4981 u12 12) u76 76),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨Z1755,Z6150,Z1755,Z1755⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7377,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3620,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1191,Z5192,Z1191,Z1191⟩,⟨Z1953,Z6494,Z1953,Z1953⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨(R Z352 u103 103),Z3860,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1382,(R (R Z5748 u56 56) u120 120),Z1382,Z1382⟩,⟨Z2151,Z6658,Z2151,Z2151⟩,Z2972⟩,⟨⟨Z557,Z4903,Z557,Z557⟩,⟨(R u29 Z1507 29),Z6012,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2293 u76 76),Z6952,(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R Z3075 u64 64)⟩,⟨⟨Z980,(R (R Z5002 u12 12) u76 76),Z980,Z980⟩,⟨(R (R Z1812 u97 97) u103 103),Z6210,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u128 Z2478 128),Z7524,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3321⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33640 ok33640)
