import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s24357 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131954482479168) (lf 57349) (lf 57349)) (node (lf 11437512784544503578662) (lf 918829986595995694) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8523604055) (lf 1130537658029604902) (lf 8523604055) (lf 8523604055)) (lf 141303956300009)) (node (node (lf 10134659219) (lf 11543085086) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 1144013269855109172) (lf 1564735) (lf 1564735)) (node (lf 16577847527) (lf 1062939679260966920) (lf 16577847527) (lf 16577847527)) (lf 3187075)) (node (node (lf 8412526037914533249156) (lf 963886874261880862) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874311) (lf 136347495694400) (lf 57729796874311) (lf 57729796874311)) (node (lf 9298240007368016167116) (lf 101165002522644) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3178821)) (node (node (lf 1062952877763674276) (lf 1134999473396383784) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834406036) (lf 139654889193596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 112434528969722038816768052) (lf 1153052357631524902) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 954875276826345507) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9076653869361651925158) (lf 11677728814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106994141370981130044981282) (lf 138003206406212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9445854497302812360888)) (node (node (lf 2080563207) (lf 1135002771930857502) (lf 2080563207) (lf 2080563207)) (node (lf 175926223028284) (lf 9298077847537477845046) (lf 175926223028284) (lf 175926223028284)) (node (lf 108807456308923179341512744) (lf 118760409694216) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195149)) (node (node (lf 127005875298439) (lf 1144052852273938462) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663051) (lf 138551887888456) (lf 1663051) (lf 1663051)) (node (lf 140203773485231) (lf 9076861016248450646038) (lf 140203773485231) (lf 140203773485231)) (lf 3539285)) (node (node (lf 16174669997) (lf 9371756731943835041836) (lf 16174669997) (lf 16174669997)) (node (lf 9076770979996205891734) (lf 16844980251) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9298276040563618513076) (lf 118760409792580) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 109964249595934))) (node (node (node (lf 1543577607) (lf 16107044899) (lf 1543577607) (lf 1543577607)) (node (lf 499739) (lf 819754094670823476) (lf 499739) (lf 499739)) (node (lf 7047258181) (lf 138004279394384) (lf 7047258181) (lf 7047258181)) (lf 14020088513050675216444)) (node (node (lf 253979) (lf 963870381587218462) (lf 253979) (lf 253979)) (node (lf 46734412128261) (lf 1116992771199860790) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449976939) (lf 17179983884) (lf 7449976939) (lf 7449976939)) (lf 3227941)) (node (node (lf 15637749927) (lf 963862685005905960) (lf 15637749927) (lf 15637749927)) (node (lf 129756131049668) (lf 9298113888429124780108) (lf 129756131049668) (lf 129756131049668)) (node (lf 1657386792662138960) (lf 118758262308900) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3162467)) (node (node (lf 16308936883) (lf 7822338316140471222316) (lf 16308936883) (lf 16308936883)) (node (lf 778323) (lf 16845832204) (lf 778323) (lf 778323)) (node (lf 113039213253971786519593014) (lf 140753461166160) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 94568939257900))) (node (node (node (lf 9740205152082650513412) (lf 1135039060579942512) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 2056371) (lf 9298077846437966217268) (lf 2056371) (lf 2056371)) (node (lf 15369543845) (lf 140754334629998) (lf 15369543845) (lf 15369543845)) (lf 141304358887647)) (node (node (lf 1351717) (lf 109957605818398) (lf 1351717) (lf 1351717)) (node (lf 12027736550504451858498) (lf 14362001472) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 110016824881924623630630956) (lf 140753461166092) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3424565)) (node (node (lf 15772016811) (lf 9150503887250951602216) (lf 15772016811) (lf 15772016811)) (node (lf 16309199059) (lf 136353669906516) (lf 16309199059) (lf 16309199059)) (node (lf 16443662515) (lf 1153056755543883812) (lf 16443662515) (lf 16443662515)) (lf 3285391)) (node (node (lf 101716973625493) (lf 9371900847131911159852) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321749) (lf 1130533258775068692) (lf 6510321749) (lf 6510321749)) (lf 140204310192311) (lf 12215148598)))) (node (node (node (node (lf 1138821) (lf 139651063988288) (lf 1138821) (lf 1138821)) (node (lf 101717107957927) (lf 95663954591790) (lf 101717107957927) (lf 101717107957927)) (node (lf 17047478486) (lf 138001998348358) (lf 17047478486) (lf 17047478486)) (lf 136905775325369)) (node (node (lf 3556941843) (lf 1116987273641295902) (lf 3556941843) (lf 3556941843)) (node (lf 8523358271) (lf 918834384642506806) (lf 8523358271) (lf 8523358271)) (node (lf 16577781927) (lf 118758396182536) (lf 16577781927) (lf 16577781927)) (lf 3293443)) (node (node (lf 56628003282983) (lf 1135023662652096542) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120437257) (lf 1144046255204073536) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298226494919463764140) (lf 828752501456273430) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342661)) (node (node (lf 61026049810447) (lf 6715398563727063498796) (lf 61026049810447) (lf 61026049810447)) (node (lf 1761367) (lf 1080980466318442580) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 140750643200068) (lf 139104664576213) (lf 139104664576213)) (lf 3473789))) (node (node (node (lf 2483101701) (lf 1080976073842098252) (lf 2483101701) (lf 2483101701)) (node (lf 9076653868811560468630) (lf 954858784957300782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 1130537660042870852) (lf 1876163) (lf 1876163)) (lf 2056315)) (node (node (lf 47832447049751) (lf 918833285130780702) (lf 47832447049751) (lf 47832447049751)) (node (lf 21475369020) (lf 12214599734) (lf 21475369020) (lf 21475369020)) (node (lf 136904835915977) (lf 140750776483848) (lf 136904835915977) (lf 136904835915977)) (lf 3326223)) (node (node (lf 8486322021408760414342) (lf 774711501327269928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772246155) (lf 1135017065582428232) (lf 15772246155) (lf 15772246155)) (node (lf 1080995317913796782) (lf 8707610890496253411364) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3539287)) (node (node (lf 16174653609) (lf 7896026213243641315372) (lf 16174653609) (lf 16174653609)) (node (lf 136903762043093) (lf 138001863180296) (lf 136903762043093) (lf 136903762043093)) (node (lf 9298276040562678857908) (lf 140751985475652) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 1597470))) (node (node (node (lf 4764852231) (lf 16912449571) (lf 4764852231) (lf 4764852231)) (node (lf 516123) (lf 963869282075672628) (lf 516123) (lf 516123)) (node (lf 7852564549) (lf 138005219033168) (lf 7852564549) (lf 7852564549)) (lf 9445872513900345131228)) (node (node (lf 14765490324) (lf 1144014369366392862) (lf 14765490324) (lf 14765490324)) (node (lf 97926681115943859833552900) (lf 109957605818432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726059) (lf 118757322309644) (lf 15906726059) (lf 15906726059)) (lf 3227943)) (node (node (lf 128105521160357) (lf 7527172394363048755240) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750395977) (lf 9298122895628379537484) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363561) (lf 1098968476817162276) (lf 141303419363561) (lf 141303419363561)) (lf 3309923)) (node (node (lf 1482805) (lf 9298077842039919706156) (lf 1482805) (lf 1482805)) (node (lf 1827037) (lf 138004547862540) (lf 1827037) (lf 1827037)) (node (lf 136905775538391) (lf 1153052362060709992) (lf 136905775538391) (lf 136905775538391)) (lf 963877534184423468))) (node (node (node (lf 42334217674757) (lf 92363272028190) (lf 42334217674757) (lf 42334217674757)) (node (lf 4362575925) (lf 12080382004) (lf 4362575925) (lf 4362575925)) (node (lf 7047274567) (lf 17179967496) (lf 7047274567) (lf 7047274567)) (lf 9445881521099197104318)) (node (node (lf 55528894275589) (lf 112156629106718) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023060679) (lf 16912449600) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127639757) (lf 1062939679260966926) (lf 139104127639757) (lf 139104127639757)) (lf 3424567)) (node (node (lf 24741897609229) (lf 117659019165736) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135043605) (lf 131955757547606) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867123) (lf 1062950678270148646) (lf 68727597867123) (lf 68727597867123)) (lf 3178869)) (node (node (lf 134702322458773) (lf 9371909854331165917228) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369941) (lf 101165137092630) (lf 8389369941) (lf 8389369941)) (lf 9372063017957968232630) (lf 1135014320695902262)))) (node (node (node (node (lf 1138823) (lf 13423370312) (lf 1138823) (lf 1138823)) (node (lf 101717107859607) (lf 1144009971319963694) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457348688) (lf 138004548485228) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 136905641238745)) (node (node (lf 14295408787) (lf 95661806960670) (lf 14295408787) (lf 14295408787)) (node (lf 4228243487) (lf 100062001102902) (lf 4228243487) (lf 4228243487)) (node (lf 66527500738633) (lf 108863999754248) (lf 66527500738633) (lf 66527500738633)) (lf 3482023)) (node (node (lf 88859811120682653817520134) (lf 1135024762163740702) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147973) (lf 918844281589432392) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826572574823) (lf 101165136740374) (lf 69826572574823) (lf 69826572574823)) (lf 3293511)) (node (node (lf 11142328850567594852366) (lf 783720899605282860) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748119) (lf 9372081013107238862932) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028021) (lf 17181638840) (lf 139104933028021) (lf 139104933028021)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 14362001443) (lf 4630618117) (lf 4630618117)) (node (lf 101717040857256) (lf 9298122879135705120814) (lf 101717040857256) (lf 101717040857256)) (node (lf 1892547) (lf 138003206422598) (lf 1892547) (lf 1892547)) (lf 2072827)) (node (node (lf 117657878806662) (lf 1080962874132037662) (lf 117657878806662) (lf 117657878806662)) (node (lf 680003) (lf 7896161326730020814902) (lf 680003) (lf 680003)) (node (lf 136905372803241) (lf 127557845188616) (lf 136905372803241) (lf 136905372803241)) (lf 3424537)) (node (node (lf 57727112241189) (lf 783718698434543656) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710789) (lf 131955086458956) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 101166076264484) (lf 1974385) (lf 1974385)) (lf 3318163)) (node (node (lf 1466419) (lf 918828887084367916) (lf 1466419) (lf 1466419)) (node (lf 136354006221012) (lf 138004279394312) (lf 136354006221012) (lf 136354006221012)) (node (lf 66528440377399) (lf 1044943972181082182) (lf 66528440377399) (lf 66528440377399)) (lf 138551552344094))) (node (node (node (lf 11208417415) (lf 17046986878) (lf 11208417415) (lf 11208417415)) (node (lf 1564861) (lf 1144013269854847028) (lf 1564861) (lf 1564861)) (node (lf 16443580645) (lf 1130534363923857512) (lf 16443580645) (lf 16443580645)) (lf 9335178535360133824700)) (node (node (lf 303139) (lf 116553870213150) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 954875276826345536) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941613) (lf 140748628738060) (lf 1941613) (lf 1941613)) (lf 3457321)) (node (node (lf 3154485291) (lf 900812290893873192) (lf 3154485291) (lf 3154485291)) (node (lf 1513262256791060552) (lf 9150666036628746534988) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16175177961) (lf 140751985213476) (lf 16175177961) (lf 16175177961)) (lf 3260777)) (node (node (lf 11363716799950764670996) (lf 11543511084) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1827027) (lf 16845832206) (lf 1827027) (lf 1827027)) (node (lf 140204444672183) (lf 1153056760375722092) (lf 140204444672183) (lf 140204444672183)) (lf 95663954444323))) (node (node (node (lf 1207006484530044938) (lf 92365419511838) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 8389107765) (lf 954862083492184116) (lf 8389107765) (lf 8389107765)) (node (lf 7449927719) (lf 17179983880) (lf 7449927719) (lf 7449927719)) (lf 141304358969585)) (node (node (lf 88255274414894044026257412) (lf 1144026463994478622) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575462789314) (lf 1117009263874179136) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132507057823949) (lf 17181376526) (lf 132507057823949) (lf 132507057823949)) (lf 3350935)) (node (node (lf 11068532857727317475340) (lf 139649252048936) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544308434414017740820) (lf 16107044960) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 68727329415221) (lf 140748629082150) (lf 68727329415221) (lf 68727329415221)) (lf 3277175)) (node (node (lf 9002839869819446395028) (lf 1144008871808598060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810645) (lf 138001058676774) (lf 1810645) (lf 1810645)) (lf 2039929) (lf 524323)))) (node (node (node (node (lf 1204363) (lf 13690830883) (lf 1204363) (lf 1204363)) (node (lf 135801968418983) (lf 7896125293534955274286) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 17181376539) (lf 942181) (lf 942181)) (lf 141303956185273)) (node (node (lf 954862087049461892) (lf 963865983540641822) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114325175) (lf 900819987475267638) (lf 17114325175) (lf 17114325175)) (node (lf 66528037642281) (lf 129754720993288) (lf 66528037642281) (lf 66528037642281)) (lf 3227913)) (node (node (lf 127005875314855) (lf 139646433230878) (lf 127005875314855) (lf 127005875314855)) (node (lf 118760746303684) (lf 117661166649416) (lf 118760746303684) (lf 118760746303684)) (node (lf 13503521126143666995246) (lf 1098979474215436310) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3244369)) (node (node (lf 16040452263) (lf 98967589650476) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415255) (lf 9372026971011221946454) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461525) (lf 140753327554668) (lf 139104664461525) (lf 139104664461525)) (lf 107214061027358))) (node (node (node (lf 13221666949) (lf 786467) (lf 13221666949) (lf 13221666949)) (node (lf 136351858475176) (lf 1135002771931267118) (lf 136351858475176) (lf 136351858475176)) (node (lf 8929278100447367282850) (lf 1130537660177088582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 2072701)) (node (node (lf 1543675913) (lf 100059853537310) (lf 1543675913) (lf 1543675913)) (node (lf 1728707) (lf 9371900852629469298742) (lf 1728707) (lf 1728707)) (node (lf 9150634525732254580904) (lf 1071986461069115400) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359007)) (node (node (lf 1333122667058085924) (lf 100066832859176) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 59929625468997) (lf 7896161338824648720460) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722695761) (lf 140749837729828) (lf 62129722695761) (lf 62129722695761)) (lf 3473761)) (node (node (lf 3691405331) (lf 94564442964012) (lf 3691405331) (lf 3691405331)) (node (lf 778333) (lf 138005219033096) (lf 778333) (lf 778333)) (node (lf 66528440279095) (lf 1153052359779008582) (lf 66528440279095) (lf 66528440279095)) (lf 13087604776))) (node (node (node (lf 2751537159) (lf 1080981571400237142) (lf 2751537159) (lf 2751537159)) (node (lf 1564851) (lf 7822338320538517733428) (lf 1564851) (lf 1564851)) (node (lf 15906676933) (lf 1130534364192292972) (lf 15906676933) (lf 15906676933)) (lf 14093884496544902529086)) (node (node (lf 1351843) (lf 136347495432222) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 1117004865827602496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930605) (lf 17180524556) (lf 68727060930605) (lf 68727060930605)) (lf 3277107)) (node (node (lf 11745468587) (lf 7822338313941447966760) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 9372081008709192351820) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 9003074047650059616292) (lf 1990771) (lf 1990771)) (lf 3195245)) (node (node (lf 134702322573461) (lf 7896161321232462676012) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056403) (lf 17181925390) (lf 2056403) (lf 2056403)) (lf 140204310421719) (lf 900827139937992756))) (node (node (node (lf 1215988393071165446) (lf 810742494416699422) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16980091061) (lf 9371909858729212428340) (lf 16980091061) (lf 16980091061)) (node (lf 16040927463) (lf 891802890870751240) (lf 16040927463) (lf 16040927463)) (lf 141304291885296)) (node (node (lf 125906229436549) (lf 16107044894) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 1117010363385823296) (lf 1646665) (lf 1646665)) (node (lf 139104127590605) (lf 140753058463758) (lf 139104127590605) (lf 139104127590605)) (lf 3473729)) (node (node (lf 15906218155) (lf 963862685677174824) (lf 15906218155) (lf 15906218155)) (node (lf 134704738771093) (lf 136355548954736) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528305913909) (lf 8707908129171172032550) (lf 66528305913909) (lf 66528305913909)) (lf 3449251)) (node (node (lf 30239992635415) (lf 9297969756748374245422) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 138003206160422) (lf 1826911) (lf 1826911)) (lf 206716307144808) (lf 117653516058659))))) (node (node (node (node (node (lf 286725) (lf 136352529055808) (lf 286725) (lf 286725)) (node (lf 11437512784544503578646) (lf 11677466670) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376054815) (lf 1130538757541249062) (lf 6376054815) (lf 6376054815)) (lf 141303956299993)) (node (node (lf 12013707411) (lf 954857684640038942) (lf 12013707411) (lf 12013707411)) (node (lf 4362592311) (lf 9298239976024551850036) (lf 4362592311) (lf 4362592311)) (node (lf 16040911047) (lf 1098968476816801800) (lf 16040911047) (lf 16040911047)) (lf 3195139)) (node (node (lf 8412526040113556504708) (lf 116554675683358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 138546787385408) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368016167084) (lf 1098979474081218580) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3195205)) (node (node (lf 1433647) (lf 9150666016837537234984) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 9150548947436481200212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104933028083) (lf 891820490707484740) (lf 139104933028083) (lf 139104933028083)) (lf 3391869))) (node (node (node (lf 1089541) (lf 954875284275494988) (lf 1089541) (lf 1089541)) (node (lf 9076653869361651925142) (lf 131953073193006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892581) (lf 1130531062973005892) (lf 1892581) (lf 1892581)) (lf 9445854497302812229816)) (node (node (lf 3691241495) (lf 1144009971319816222) (lf 3691241495) (lf 3691241495)) (node (lf 175926223028284) (lf 9371864823832450269238) (lf 175926223028284) (lf 175926223028284)) (node (lf 108807751456828358694338600) (lf 140750642249736) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3244301)) (node (node (lf 6715398561535624495238) (lf 6420241649148895789096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7181279307) (lf 139651399532616) (lf 7181279307) (lf 7181279307)) (node (lf 140203773452463) (lf 828753601907441700) (lf 140203773452463) (lf 140203773452463)) (lf 3359063)) (node (node (lf 1433769) (lf 819749694476828716) (lf 1433769) (lf 1433769)) (node (lf 9076798002144061472918) (lf 16844423176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298276040563618382004) (lf 1044942872669454404) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 112163272884254))) (node (node (node (lf 2617319431) (lf 16107462768) (lf 2617319431) (lf 2617319431)) (node (lf 1007677) (lf 9371765743541136310324) (lf 1007677) (lf 1007677)) (node (lf 7047258149) (lf 138004547862608) (lf 7047258149) (lf 7047258149)) (lf 14020088513050138345532)) (node (node (lf 221203) (lf 100062001020958) (lf 221203) (lf 221203)) (node (lf 97926090784102505085681668) (lf 1135007169977778230) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133265261412394) (lf 738671705165299724) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3309861)) (node (node (lf 128105521160359) (lf 92365419708456) (lf 128105521160359) (lf 128105521160359)) (node (lf 129757137707210) (lf 9371900864724097204300) (lf 129757137707210) (lf 129757137707210)) (node (lf 1657386792527921232) (lf 1044925280483409956) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3195235)) (node (node (lf 12282388627) (lf 7896125292435443646508) (lf 12282388627) (lf 12282388627)) (node (lf 1007711) (lf 138001863180300) (lf 1007711) (lf 1007711)) (node (lf 113038991888536552793096246) (lf 140753059381352) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 900827139401121836))) (node (node (node (lf 1006739467) (lf 774711497837576222) (lf 1006739467) (lf 1006739467)) (node (lf 2056363) (lf 9371864822732938641460) (lf 2056363) (lf 2056363)) (node (lf 1892455) (lf 140754334695542) (lf 1892455) (lf 1892455)) (lf 9445881521099734106334)) (node (node (lf 29140078370853) (lf 13690830878) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027664485213765386246) (lf 786496) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 110016382146554406048989228) (lf 118757322309646) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3506485)) (node (node (lf 15771984011) (lf 9298077839840896450600) (lf 15771984011) (lf 15771984011)) (node (lf 16309215443) (lf 138552693194836) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 101166210482214) (lf 16577880275) (lf 16577880275)) (lf 3375473)) (node (node (lf 134702591025317) (lf 963864884700430380) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510321741) (lf 1130537656821645332) (lf 6510321741) (lf 6510321741)) (lf 135805189939383) (lf 12214362166)))) (node (node (node (node (lf 1204357) (lf 918844280247222307) (lf 1204357) (lf 1204357)) (node (lf 101717107957911) (lf 1080959575597252654) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401457348688) (lf 16845832272) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141303956283625)) (node (node (lf 3556941829) (lf 1135001672419213342) (lf 3556941829) (lf 3556941829)) (node (lf 4228309039) (lf 12214337590) (lf 4228309039) (lf 4228309039)) (node (lf 15503777959) (lf 1062940778772611080) (lf 15503777959) (lf 15503777959)) (lf 3326211)) (node (node (lf 56628540203047) (lf 1144030862041055262) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 1135043453861691456) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298240007367613317292) (lf 738672807629848598) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3162439)) (node (node (lf 61026049777679) (lf 783720897457799212) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 1117009263874277460) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 1044943977549987910) (lf 139104664576181) (lf 139104664576181)) (lf 3506557))) (node (node (node (lf 4630585349) (lf 1135019269370642508) (lf 4630585349) (lf 4630585349)) (node (lf 101717107974313) (lf 9298113871936450363438) (lf 101717107974313) (lf 101717107974313)) (node (lf 1876131) (lf 1130538759554515012) (lf 1876131) (lf 1876131)) (lf 1024123)) (node (node (lf 118209782145171) (lf 12080021534) (lf 118209782145171) (lf 118209782145171)) (node (lf 565315) (lf 131953610063926) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 14496169992) (lf 136905372803301) (lf 136905372803301)) (lf 3391763)) (node (node (lf 8486322024707295297670) (lf 8855211866882985787432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053954476615417994) (lf 116561923440716) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1144046262788374702) (lf 9002758795676143108132) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3359067)) (node (node (lf 1974445) (lf 819749696624312364) (lf 1974445) (lf 1974445)) (node (lf 136903762043081) (lf 138001997414408) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023543) (lf 1153049061109858372) (lf 2023543) (lf 2023543)) (lf 6442999838))) (node (node (node (lf 2617434119) (lf 16912769148) (lf 2617434119) (lf 2617434119)) (node (lf 1007679) (lf 98962489475124) (lf 1007679) (lf 1007679)) (node (lf 7852564517) (lf 17181925456) (lf 7852564517) (lf 7852564517)) (lf 9445872513900345131196)) (node (node (lf 10551816850382935736334) (lf 109955995140126) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 117111747322053) (lf 1080973869248479296) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040943819) (lf 90165322481676) (lf 16040943819) (lf 16040943819)) (lf 3260711)) (node (node (lf 15637881001) (lf 109962437656616) (lf 15637881001) (lf 15637881001)) (node (lf 62127843418185) (lf 9371909871923351961676) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194345) (lf 1107975676206120996) (lf 16175194345) (lf 16175194345)) (lf 3342691)) (node (node (lf 64324987412517) (lf 9371864818334892130348) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810643) (lf 138004682096652) (lf 1810643) (lf 1810643)) (node (lf 136905775538359) (lf 9076870070726705397868) (lf 136905775538359) (lf 136905775538359)) (lf 94568939520044))) (node (node (node (lf 1206988890263601156) (lf 900812289282998302) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4362575917) (lf 131953475846196) (lf 4362575917) (lf 4362575917)) (node (lf 7047274535) (lf 90162369511432) (lf 7047274535) (lf 7047274535)) (lf 9408965512754617893054)) (node (node (lf 88253503491431971867082756) (lf 1080976068271767582) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118210990497927) (lf 17046683712) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127639725) (lf 140748494503950) (lf 139104127639725) (lf 139104127639725)) (lf 3359035)) (node (node (lf 59926403915789) (lf 11275075624) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879364) (lf 136353804124246) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 66528306159701) (lf 140749837746214) (lf 66528306159701) (lf 66528306159701)) (lf 3228021)) (node (node (lf 6936804533563976614036) (lf 1080958476085887020) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8389369933) (lf 138001058545686) (lf 8389369933) (lf 8389369933)) (lf 9150697582724241866934) (lf 109964249595968)))) (node (node (node (node (lf 1204359) (lf 954873085252239432) (lf 1204359) (lf 1204359)) (node (lf 135802102669479) (lf 109962840309806) (lf 135802102669479) (lf 135802102669479)) (node (lf 193520556818512) (lf 138004682702958) (lf 193520556818512) (lf 193520556818512)) (lf 136905641238713)) (node (node (lf 12147925125) (lf 918829986595848222) (lf 12147925125) (lf 12147925125)) (node (lf 8523341871) (lf 1116992771199598646) (lf 8523341871) (lf 8523341871)) (node (lf 66527500738601) (lf 12348686344) (lf 66527500738601) (lf 66527500738601)) (lf 3547567)) (node (node (lf 88859811120685952352403462) (lf 1144031961552699422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906183) (lf 8855355999663247949896) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826572574767) (lf 118759605059606) (lf 69826572574767) (lf 69826572574767)) (lf 3342663)) (node (node (lf 11745452199) (lf 9297942734051098345516) (lf 11745452199) (lf 11745452199)) (node (lf 122610110881943) (lf 1080981565830070358) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641205973) (lf 1062977067757174888) (lf 136905641205973) (lf 136905641205973)) (lf 3441023))) (node (node (node (lf 4630683653) (lf 14362632278) (lf 4630683653) (lf 4630683653)) (node (lf 1116994424628740264) (lf 9371909855430677545006) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1990891) (lf 1130531063107223622) (lf 1990891) (lf 1990891)) (lf 2089211)) (node (node (lf 117659959222418) (lf 1116991671687872542) (lf 117659959222418) (lf 117659959222418)) (node (lf 1614019) (lf 954863183003811894) (lf 1614019) (lf 1614019)) (node (lf 9150666052579048063176) (lf 17181638664) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473689)) (node (node (lf 57727112241161) (lf 783718700582027304) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 136353133035596) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856946281) (lf 118759605174308) (lf 62129856946281) (lf 62129856946281)) (lf 3375457)) (node (node (lf 3691421747) (lf 11543248940) (lf 3691421747) (lf 3691421747)) (node (lf 1117012018962530504) (lf 138004547862536) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 69827109511271) (lf 1044953874094161990) (lf 69827109511271) (lf 69827109511271)) (lf 139651063988254))) (node (node (node (lf 13355901063) (lf 17046683715) (lf 13355901063) (lf 13355901063)) (node (lf 1548467) (lf 109963242962996) (lf 1548467) (lf 1548467)) (node (lf 15638241477) (lf 1130537662458789992) (lf 15638241477) (lf 15638241477)) (lf 2089087)) (node (node (lf 319523) (lf 117653516058654) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 963882476215304256) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129722712141) (lf 14497021964) (lf 62129722712141) (lf 62129722712141)) (lf 3391789)) (node (node (lf 3020251147) (lf 9150485872852442087464) (lf 3020251147) (lf 3020251147)) (node (lf 1513271052884082760) (lf 9372026965513663807564) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 17248952557) (lf 8707908128071660404772) (lf 17248952557) (lf 17248952557)) (lf 3309929)) (node (node (lf 101716973740197) (lf 131952938975276) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827019) (lf 138001863180302) (lf 1827019) (lf 1827019)) (lf 136905775440087) (lf 1080971124630487086))) (node (node (node (lf 1207006484530044932) (lf 1134999473395925022) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 8389107757) (lf 9150539922645040398388) (lf 8389107757) (lf 8389107757)) (node (lf 7986798663) (lf 101165136265224) (lf 7986798663) (lf 7986798663)) (lf 141304224751857)) (node (node (lf 99517413531813) (lf 14227767326) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035937878814244998) (lf 1135023662652096576) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104396091597) (lf 140750776483854) (lf 139104396091597) (lf 139104396091597)) (lf 3375425)) (node (node (lf 11068532865973856059404) (lf 954855486422417448) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12544308438262509764628) (lf 16643981408) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727597867093) (lf 1044953871946678310) (lf 68727597867093) (lf 68727597867093)) (lf 3309943)) (node (node (lf 9002857884217955877012) (lf 810743594733699118) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980353229) (lf 1130511269750145062) (lf 16980353229) (lf 16980353229)) (lf 66528440393833) (lf 1335360)))) (node (node (node (node (lf 1597579) (lf 13691543628) (lf 1597579) (lf 1597579)) (node (lf 105015642742935) (lf 918829987938271278) (lf 105015642742935) (lf 105015642742935)) (node (lf 827459) (lf 17181925560) (lf 827459) (lf 827459)) (lf 141303956054201)) (node (node (lf 1237015) (lf 95663954444318) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 112162400469046) (lf 17114325167) (lf 17114325167)) (node (lf 62129453998121) (lf 134152767569928) (lf 62129453998121) (lf 62129453998121)) (lf 3293449)) (node (node (lf 100617059360903) (lf 1117024657037197342) (lf 100617059360903) (lf 100617059360903)) (node (lf 127556839325892) (lf 13422559304) (lf 127556839325892) (lf 127556839325892)) (node (lf 140203907735787) (lf 140749837615126) (lf 140203907735787) (lf 140203907735787)) (lf 3391829)) (node (node (lf 131403384971431) (lf 810742497369554988) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 1135039055815114848) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 140753461772398) (lf 139104664461493) (lf 139104664461493)) (lf 107214463729694))) (node (node (node (lf 13221798021) (lf 1335392) (lf 13221798021) (lf 13221798021)) (node (lf 136351858458792) (lf 1144009971320225838) (lf 136351858458792) (lf 136351858458792)) (node (lf 1876069) (lf 1130538759688732742) (lf 1876069) (lf 1876069)) (lf 68727329366077)) (node (node (lf 18790662164) (lf 918834384642424862) (lf 18790662164) (lf 18790662164)) (node (lf 1613893) (lf 963870382258569270) (lf 1613893) (lf 1613893)) (node (lf 9150666052579047833768) (lf 1108015258624950280) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440927)) (node (node (lf 1333122667058069512) (lf 7822239234749645635624) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 59928551661581) (lf 954875277631717452) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577312605488510992464) (lf 882795692287361060) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3490145)) (node (node (lf 92487031301390908245950482) (lf 1116987273641459756) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 761939) (lf 17181925384) (lf 761939) (lf 761939)) (node (lf 66528440148023) (lf 17181638736) (lf 66528440148023) (lf 66528440148023)) (lf 1080956280485314600))) (node (node (node (lf 2751537157) (lf 1135024766928781398) (lf 2751537157) (lf 2751537157)) (node (lf 1564843) (lf 7896125296833490157620) (lf 1564843) (lf 1564843)) (node (lf 15906676901) (lf 1130537662727225452) (lf 15906676901) (lf 15906676901)) (lf 14093884496544902398014)) (node (node (lf 1368227) (lf 138546787123230) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 1135019264605519936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129722466349) (lf 17181638668) (lf 62129722466349) (lf 62129722466349)) (lf 3326259)) (node (node (lf 11611234443) (lf 7896125290236420390952) (lf 11611234443) (lf 11611234443)) (node (lf 5839167571) (lf 117661971955796) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 9076861023945032040484) (lf 7986913395) (lf 7986913395)) (lf 3244397)) (node (node (lf 103916265447589) (lf 954857685445673004) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056395) (lf 138001058529300) (lf 2056395) (lf 2056395)) (lf 140204310421687) (lf 12080144436))) (node (node (node (lf 1215997189164187654) (lf 819749693805658142) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1548461) (lf 1080962874132398132) (lf 1548461) (lf 1548461)) (node (lf 16577798375) (lf 90165322481672) (lf 16577798375) (lf 16577798375)) (lf 141304291852528)) (node (node (lf 6641602578041397330052) (lf 16643981342) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453701) (lf 1135024762163740736) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127590573) (lf 1108015258624950286) (lf 139104127590573) (lf 139104127590573)) (lf 3506497)) (node (node (lf 12684992677) (lf 8855401018067335692328) (lf 12684992677) (lf 12684992677)) (node (lf 134704470204565) (lf 138554572243056) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329300565) (lf 1153049059096592422) (lf 68727329300565) (lf 68727329300565)) (lf 3506553)) (node (node (lf 65424633258007) (lf 819750793988456494) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510338135) (lf 1130531060959739942) (lf 6510338135) (lf 6510338135)) (lf 136905775554793) (lf 117660831105088))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138549404860480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11437512780695877238806) (lf 954858784151830574) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8523603999) (lf 140754334040102) (lf 8523603999) (lf 8523603999)) (lf 136905775456473)) (node (node (lf 12013723795) (lf 94564442800158) (lf 12013723795) (lf 12013723795)) (node (lf 4362592303) (lf 9298276004821570879540) (lf 4362592303) (lf 4362592303)) (node (lf 16040911015) (lf 140748494503944) (lf 16040911015) (lf 16040911015)) (lf 3219847)) (node (node (lf 1368103) (lf 1080980466318344222) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 1117024657037197376) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855504637150434525356) (lf 140749837598740) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3227973)) (node (node (lf 25841409253391) (lf 9372026945722454507560) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002017000365523092) (lf 9298122900026426048596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641320661) (lf 118760410644548) (lf 136905641320661) (lf 136905641320661)) (lf 3416479))) (node (node (node (lf 872488965) (lf 963882483530252364) (lf 872488965) (lf 872488965)) (node (lf 9076626847213796245654) (lf 138550143057966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1925349) (lf 1130533261996294212) (lf 1925349) (lf 1925349)) (lf 9187586568371679461560)) (node (node (lf 5838725143) (lf 819754091852234782) (lf 5838725143) (lf 5838725143)) (node (lf 175926223028284) (lf 116560447045686) (lf 175926223028284) (lf 175926223028284)) (node (lf 136905372803303) (lf 108857020432392) (lf 136905372803303) (lf 136905372803303)) (lf 3293453)) (node (node (lf 8486322024707362447522) (lf 6641602578033813061672) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772262603) (lf 963880277863219272) (lf 15772262603) (lf 15772262603)) (node (lf 1144046262788374758) (lf 747687703466000420) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3424599)) (node (node (lf 1974447) (lf 7527091331768779194412) (lf 1974447) (lf 1974447)) (node (lf 9076798001593970114710) (lf 137999849668616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150688575524852891828) (lf 140750642348100) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 1335326))) (node (node (node (lf 4764803079) (lf 16107044931) (lf 4764803079) (lf 4764803079)) (node (lf 516147) (lf 918833285130879028) (lf 516147) (lf 516147)) (node (lf 7852630117) (lf 138004682096720) (lf 7852630117) (lf 7852630117)) (lf 141304224719085)) (node (node (lf 1548437) (lf 1116992771199516702) (lf 1548437) (lf 1548437)) (node (lf 97926681079912863791333380) (lf 1144014369366736950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960235) (lf 738672804676943884) (lf 16040960235) (lf 16040960235)) (lf 3162407)) (node (node (lf 12416524453) (lf 1080956277062369320) (lf 12416524453) (lf 12416524453)) (node (lf 1062970472097464516) (lf 8855401037858544992332) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192107241) (lf 1062939679261327396) (lf 132507192107241) (lf 132507192107241)) (lf 3228003)) (node (node (lf 16308953267) (lf 918828888426643500) (lf 16308953267) (lf 16308953267)) (node (lf 778267) (lf 16844980236) (lf 778267) (lf 778267)) (node (lf 113039213249465437307715638) (lf 1108015265201700972) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (lf 11544059948))) (node (node (node (lf 13624500363) (lf 783718697226534942) (lf 13624500363) (lf 13624500363)) (node (lf 1126004373065187498) (lf 116560312827956) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7449944167) (lf 90162369495048) (lf 7449944167) (lf 7449944167)) (lf 9445881521099734106302)) (node (node (lf 29140078338053) (lf 954875276826345502) (lf 29140078338053) (lf 29140078338053)) (node (lf 12027736542807803314182) (lf 16107044928) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 139104396091627) (lf 101166075904014) (lf 139104396091627) (lf 139104396091627)) (lf 3522869)) (node (node (lf 8633859947400709554314) (lf 9371864816135868874792) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 139652204838996) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 118759605190694) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3457393)) (node (node (lf 134702591025301) (lf 8855401020266358947884) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389402717) (lf 1130538756333289492) (lf 8389402717) (lf 8389402717)) (lf 9372063017957968363734) (lf 13087719478)))) (node (node (node (node (lf 1335429) (lf 918844288233209928) (lf 1335429) (lf 1335429)) (node (lf 105015777091751) (lf 1116988373153087534) (lf 105015777091751) (lf 105015777091751)) (node (lf 1585320401457348688) (lf 16846094520) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141303956283609)) (node (node (lf 5704687637) (lf 1144008871808172062) (lf 5704687637) (lf 5704687637)) (node (lf 4228309023) (lf 954863182198341686) (lf 4228309023) (lf 4228309023)) (node (lf 1908841) (lf 140748628738056) (lf 1908841) (lf 1908841)) (lf 3416479)) (node (node (lf 88858040197222780681601030) (lf 117654187327518) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874249) (lf 1144052852273938496) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 1153011674626949142) (lf 1957999) (lf 1957999)) (lf 3211591)) (node (node (lf 11142112669538808283150) (lf 95669054717996) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12617996332616565440534) (lf 1135023662652194900) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104933028069) (lf 140750777417798) (lf 139104933028069) (lf 139104933028069)) (lf 3539325))) (node (node (node (lf 1409392645) (lf 14227767363) (lf 1409392645) (lf 1409392645)) (node (lf 136901614297269) (lf 963865984212058158) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925351) (lf 140754334285892) (lf 1925351) (lf 1925351)) (lf 1040507)) (node (node (lf 118209782145159) (lf 954862082686615582) (lf 118209782145159) (lf 118209782145159)) (node (lf 581699) (lf 138550679928886) (lf 581699) (lf 581699)) (node (lf 136904835899561) (lf 127550328799240) (lf 136904835899561) (lf 136904835899561)) (lf 3375385)) (node (node (lf 1384489) (lf 9371720700947792756776) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 117661435084876) (lf 1679437) (lf 1679437)) (node (lf 1144046262788341934) (lf 1153012775078117412) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3391835)) (node (node (lf 1974441) (lf 9297978762848117375020) (lf 1974441) (lf 1974441)) (node (lf 136903762026697) (lf 16844980232) (lf 136903762026697) (lf 136903762026697)) (node (lf 69827109511283) (lf 9076861041537218084932) (lf 69827109511283) (lf 69827109511283)) (lf 131954482479134))) (node (node (node (lf 4764917767) (lf 16912449603) (lf 4764917767) (lf 4764917767)) (node (lf 417835) (lf 1116991671687970868) (lf 417835) (lf 417835)) (node (lf 6778560549) (lf 17181638683) (lf 6778560549) (lf 6778560549)) (lf 9445872513900345000124)) (node (node (lf 10551960982613777399830) (lf 112155286831134) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907840344261) (lf 1135017065582231616) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040943787) (lf 140748494503948) (lf 16040943787) (lf 16040943787)) (lf 3309863)) (node (node (lf 1044936279962468516) (lf 7822320299542938452008) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62128917192781) (lf 1080976068271931468) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248952559) (lf 140748494864420) (lf 17248952559) (lf 17248952559)) (lf 3178857)) (node (node (lf 11363464594523139899412) (lf 116559775957036) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1810635) (lf 138005084798988) (lf 1810635) (lf 1810635)) (node (lf 140204444672231) (lf 9076897092324469669996) (lf 140204444672231) (lf 140204444672231)) (lf 11678277678))) (node (node (node (lf 1207006482449645572) (lf 11274616862) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8389140541) (lf 138550545711156) (lf 8389140541) (lf 8389140541)) (node (lf 7986864231) (lf 12348145672) (lf 7986864231) (lf 7986864231)) (lf 141304359002361)) (node (node (lf 88255274378863047984037892) (lf 1117004865827602462) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007083520135) (lf 116554675683392) (lf 127007083520135) (lf 127007083520135)) (node (lf 130307900154029) (lf 140748628738062) (lf 130307900154029) (lf 130307900154029)) (lf 3391803)) (node (node (lf 11068316684945203691532) (lf 131952670539816) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12544200348022960848916) (lf 138552827412566) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 66528306159669) (lf 882796791798988838) (lf 66528306159669) (lf 66528306159669)) (lf 3162487)) (node (node (lf 9002857885867424759972) (lf 1116987273641721900) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804045) (lf 1130533258909286422) (lf 14832804045) (lf 14832804045)) (lf 9372063017957162926262) (lf 112161125400640)))) (node (node (node (node (lf 1335431) (lf 963880284506996808) (lf 1335431) (lf 1335431)) (node (lf 135802102669463) (lf 900815589428756526) (lf 135802102669463) (lf 135802102669463)) (node (lf 193520556802128) (lf 138005085356148) (lf 193520556802128) (lf 193520556802128)) (lf 136905641107641)) (node (node (lf 14295408773) (lf 11677319198) (lf 14295408773) (lf 14295408773)) (node (lf 8523341855) (lf 1135007169977516086) (lf 8523341855) (lf 8523341855)) (node (lf 57731139051561) (lf 14497021960) (lf 57731139051561) (lf 57731139051561)) (lf 3178761)) (node (node (lf 100617059377319) (lf 131948912312350) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906181) (lf 9298077857433082495048) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438324271) (lf 1044936278686892054) (lf 69826438324271) (lf 69826438324271)) (lf 3178833)) (node (node (lf 16040452267) (lf 9371729710346070769708) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415303) (lf 1144031961552781398) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641205941) (lf 140753059119208) (lf 136905641205941) (lf 136905641205941)) (lf 3506559))) (node (node (node (lf 4630814725) (lf 14362001475) (lf 4630814725) (lf 4630814725)) (node (lf 136351858475188) (lf 1080959575597514798) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925315) (lf 1130533262130511942) (lf 1925315) (lf 1925315)) (lf 2056435)) (node (node (lf 963870385950048390) (lf 1135006070465789982) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630403) (lf 9150539923744552026166) (lf 1630403) (lf 1630403)) (node (lf 9150666052579048063144) (lf 1062977062656868360) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490073)) (node (node (lf 57727112224777) (lf 810740298346299432) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 138552156323916) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946257) (lf 1044936279626416164) (lf 62129856946257) (lf 62129856946257)) (lf 3408225)) (node (node (lf 3557187603) (lf 954857684640202796) (lf 3557187603) (lf 3557187603)) (node (lf 136354006221000) (lf 138004682096648) (lf 136354006221000) (lf 136354006221000)) (node (lf 69827109511255) (lf 1153049061244076102) (lf 69827109511255) (lf 69827109511255)) (lf 918841537642201128))) (node (node (node (lf 13356032135) (lf 17047249022) (lf 13356032135) (lf 13356032135)) (node (lf 1548459) (lf 900818887963639860) (lf 1548459) (lf 1548459)) (node (lf 15638241445) (lf 1130538761970434152) (lf 15638241445) (lf 15638241445)) (lf 69826975227999)) (node (node (lf 352291) (lf 6442975262) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 112156629106752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 68726792478765) (lf 17181376524) (lf 68726792478765) (lf 68726792478765)) (lf 3457325)) (node (node (lf 7181017131) (lf 9298059825442386935848) (lf 7181017131) (lf 7181017131)) (node (lf 1513271053890756684) (lf 9298276018015710412876) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 17248952553) (lf 1153049058962374692) (lf 17248952553) (lf 17248952553)) (lf 3342697)) (node (node (lf 101716973740181) (lf 138550008840236) (lf 101716973740181) (lf 101716973740181)) (node (lf 2056415) (lf 138004279394318) (lf 2056415) (lf 2056415)) (lf 136905775440055) (lf 1144021519413788718))) (node (node (node (lf 25840603750411) (lf 1144006672784883742) (lf 25840603750411) (lf 25840603750411)) (node (lf 12685058221) (lf 9371900851529957670964) (lf 12685058221) (lf 12685058221)) (node (lf 7986798631) (lf 118757322309640) (lf 7986798631) (lf 7986798631)) (lf 1157564759124410608)) (node (node (lf 125906229469349) (lf 14362001438) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 1144030862041055296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091565) (lf 17180524558) (lf 139104396091565) (lf 139104396091565)) (lf 3408193)) (node (node (lf 11068532865973856010252) (lf 9150539916047970631720) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 134704738771141) (lf 16912449632) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867061) (lf 1098997067475222566) (lf 68727597867061) (lf 68727597867061)) (lf 3342711)) (node (node (lf 9002857885867424645268) (lf 98967723868206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810637) (lf 1130512369261789222) (lf 1810637) (lf 1810637)) (lf 1693419988264583272) (lf 548928)))) (node (node (node (node (lf 1335443) (lf 13690830915) (lf 1335443) (lf 1335443)) (node (lf 135802505322663) (lf 116559910174766) (lf 135802505322663) (lf 135802505322663)) (node (lf 876611) (lf 1130512371275055172) (lf 876611) (lf 876611)) (lf 136904835801273)) (node (node (lf 2080563219) (lf 1080959575597105182) (lf 2080563219) (lf 2080563219)) (node (lf 139650796011694) (lf 7896125297933001785398) (lf 139650796011694) (lf 139650796011694)) (node (lf 108807751488355205487820872) (lf 17181376520) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326217)) (node (node (lf 127005875364007) (lf 1144046255204073502) (lf 127005875364007) (lf 127005875364007)) (node (lf 127557845983430) (lf 131954818023496) (lf 127557845983430) (lf 127557845983430)) (node (lf 140203907735783) (lf 118757322784790) (lf 140203907735783) (lf 140203907735783)) (lf 3424597)) (node (node (lf 1071961176664260774) (lf 8855247897879028072492) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571270) (lf 1144046255204073568) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664330421) (lf 891820483728162884) (lf 139104664330421) (lf 139104664330421)) (lf 4496818206))) (node (node (node (lf 1105927) (lf 786499) (lf 1105927) (lf 1105927)) (node (lf 516157) (lf 7527091336166825705524) (lf 516157) (lf 516157)) (node (lf 7315726437) (lf 140754334302278) (lf 7315726437) (lf 7315726437)) (lf 14020088513050675347548)) (node (node (lf 18790662152) (lf 12214255646) (lf 18790662152) (lf 18790662152)) (node (lf 46734412161093) (lf 8855401025763917086774) (lf 46734412161093) (lf 46734412161093)) (node (lf 9150666052578913616040) (lf 140753326931976) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3490079)) (node (node (lf 11342766245) (lf 819747497601056808) (lf 11342766245) (lf 11342766245)) (node (lf 1062970472097464516) (lf 8855392030659290234956) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792662171752) (lf 891802891542118436) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3514795)) (node (node (lf 12282405043) (lf 900814489917128748) (lf 12282405043) (lf 12282405043)) (node (lf 1007709) (lf 16844439564) (lf 1007709) (lf 1007709)) (node (lf 69826975260759) (lf 140753058463824) (lf 69826975260759) (lf 69826975260759)) (lf 1080971124227833896))) (node (node (node (lf 4899020805) (lf 138549404860512) (lf 4899020805) (lf 4899020805)) (node (lf 2056383) (lf 918833286473154612) (lf 2056383) (lf 2056383)) (node (lf 16443547845) (lf 1130538762238869612) (lf 16443547845) (lf 16443547845)) (lf 14093884496544365527102)) (node (node (lf 1400995) (lf 139646432968734) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 1144026463994478656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792429613) (lf 140753058463756) (lf 68726792429613) (lf 68726792429613)) (lf 3375413)) (node (node (lf 15772000427) (lf 918826689403387944) (lf 15772000427) (lf 15772000427)) (node (lf 7718232147) (lf 14227865684) (lf 7718232147) (lf 7718232147)) (node (lf 7718199347) (lf 1153052357497307172) (lf 7718199347) (lf 7718199347)) (lf 3162479)) (node (node (lf 103916265447573) (lf 8855392013067104190508) (lf 103916265447573) (lf 103916265447573)) (node (lf 1126021967398977738) (lf 137998642053140) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 140204310323415) (lf 13087703092))) (node (node (node (lf 1543675923) (lf 94562295316510) (lf 1543675923) (lf 1543675923)) (node (lf 16980091053) (lf 1116991671688233012) (lf 16980091053) (lf 16980091053)) (node (lf 15638257863) (lf 118758261948424) (lf 15638257863) (lf 15638257863)) (lf 141304157634800)) (node (node (lf 8412526040113757855906) (lf 16912449566) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259987013) (lf 1144031961552699456) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497500845) (lf 140753461166094) (lf 130307497500845) (lf 130307497500845)) (lf 3522881)) (node (node (lf 15906218149) (lf 1080956277062631464) (lf 15906218149) (lf 15906218149)) (node (lf 9003002018649834406084) (lf 139654083887216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329300533) (lf 9076861025044543668262) (lf 68727329300533) (lf 68727329300533)) (lf 3539321)) (node (node (lf 65424633159703) (lf 819750796135940142) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523620447) (lf 1130533259983028262) (lf 8523620447) (lf 8523620447)) (lf 136905775554777) (lf 6442975267))))) (node (node (node (node (node (lf 1106053) (lf 138551552344128) (lf 1106053) (lf 1106053)) (node (lf 11437512784544503480342) (lf 963865983540789294) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 17114587351) (lf 138001864130628) (lf 17114587351) (lf 17114587351)) (lf 136905775456441)) (node (node (lf 1220629) (lf 1080958476085461022) (lf 1220629) (lf 1220629)) (node (lf 4362592287) (lf 9372080995515052818484) (lf 4362592287) (lf 4362592287)) (node (lf 16577781959) (lf 101166210138120) (lf 16577781959) (lf 16577781959)) (lf 3227907)) (node (node (lf 30239724216359) (lf 1117009263874179102) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 1135039055815114816) (lf 57729796874309) (lf 57729796874309)) (node (lf 9298240007368015970476) (lf 9076861015148939018260) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3293509)) (node (node (lf 61026049810471) (lf 9372080988917983051816) (lf 61026049810471) (lf 61026049810471)) (node (lf 9003002018649834291348) (lf 9371909876321398472788) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905641320629) (lf 1044942878038360132) (lf 136905641320629) (lf 136905641320629)) (lf 3441021))) (node (node (node (lf 1409359877) (lf 112161125564492) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651826838) (lf 139649654702126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 1130534361507938372) (lf 1990885) (lf 1990885)) (lf 9445854497302006923448)) (node (node (lf 5838921751) (lf 98960341893150) (lf 5838921751) (lf 5838921751)) (node (lf 21475369022) (lf 117659958689846) (lf 21475369022) (lf 21475369022)) (node (lf 132506789404873) (lf 118760543928328) (lf 132506789404873) (lf 132506789404873)) (lf 3244303)) (node (node (lf 8486285992611741450374) (lf 774711499179786280) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 1117002666804510792) (lf 13758980235) (lf 13758980235)) (node (lf 9372026984762366017710) (lf 972868789983297572) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3490135)) (node (node (lf 1417385) (lf 100067101294636) (lf 1417385) (lf 1417385)) (node (lf 119311441764553) (lf 16845832200) (lf 119311441764553) (lf 119311441764553)) (node (lf 9298262528114529304756) (lf 1044953873959944260) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 548894))) (node (node (node (lf 1543626759) (lf 16107724912) (lf 1543626759) (lf 1543626759)) (node (lf 516139) (lf 12080119860) (lf 516139) (lf 516139)) (node (lf 7315693637) (lf 138005084799056) (lf 7315693637) (lf 7315693637)) (lf 141304224653533)) (node (node (lf 1810581) (lf 1135007169977434142) (lf 1810581) (lf 1810581)) (node (lf 97926681115941660810297348) (lf 13422362688) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726091) (lf 101165136265228) (lf 15906726091) (lf 15906726091)) (lf 3211559)) (node (node (lf 15637749925) (lf 1144006672785080360) (lf 15637749925) (lf 15637749925)) (node (lf 129757137707204) (lf 9150548943038434689100) (lf 129757137707204) (lf 129757137707204)) (node (lf 16175194349) (lf 1071946878650286116) (lf 16175194349) (lf 16175194349)) (lf 3260771)) (node (node (lf 8929043885775664726162) (lf 9150503889449974857772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608356753915930) (lf 138004279394316) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204444672243) (lf 9076861061328427384936) (lf 140204444672243) (lf 140204444672243)) (lf 13087637548))) (node (node (node (lf 13557383307) (lf 819747494782369822) (lf 13557383307) (lf 13557383307)) (node (lf 1548349) (lf 117659824472116) (lf 1548349) (lf 1548349)) (node (lf 7986815079) (lf 12348129288) (lf 7986815079) (lf 7986815079)) (lf 9445881521099733975230)) (node (node (lf 55528894341157) (lf 963882476215304222) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 16643981376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057873101) (lf 90165322481678) (lf 132507057873101) (lf 132507057873101)) (lf 3359031)) (node (node (lf 1417261) (lf 116559507521576) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 14362083414) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1044936279760633894) (lf 2007157) (lf 2007157)) (lf 3482023)) (node (node (lf 103915996881045) (lf 9298122878036193493036) (lf 103915996881045) (lf 103915996881045)) (node (lf 6241820749) (lf 140754333892628) (lf 6241820749) (lf 6241820749)) (lf 9372063017957968363702) (lf 963877534855512118)))) (node (node (node (node (lf 1597573) (lf 13422362691) (lf 1597573) (lf 1597573)) (node (lf 105015777091735) (lf 1135002771931004974) (lf 105015777091735) (lf 105015777091735)) (node (lf 193520556818524) (lf 138004280049768) (lf 193520556818524) (lf 193520556818524)) (lf 141303956283577)) (node (node (lf 12147925139) (lf 819750793317302302) (lf 12147925139) (lf 12147925139)) (node (lf 8523341879) (lf 963870381587300406) (lf 8523341879) (lf 8523341879)) (node (lf 62129454227529) (lf 107764488110088) (lf 62129454227529) (lf 62129454227529)) (lf 3449251)) (node (node (lf 88859811084653856798556166) (lf 1080981565829988382) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125765) (lf 112163608428616) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129856929839) (lf 828753600967917590) (lf 62129856929839) (lf 62129856929839)) (lf 3227975)) (node (node (lf 11142328850567594852390) (lf 7895990184446622285868) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104422856248672278) (lf 9298239993616737894484) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028053) (lf 17181376592) (lf 139104933028053) (lf 139104933028053)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 14228676692) (lf 2483134469) (lf 2483134469)) (node (lf 136901614297257) (lf 8855401021365870575662) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990887) (lf 138001997496390) (lf 1990887) (lf 1990887)) (lf 1007723)) (node (node (lf 100065692762246) (lf 98962489376798) (lf 100065692762246) (lf 100065692762246)) (node (lf 614467) (lf 139650191573046) (lf 614467) (lf 614467)) (node (lf 136905372803273) (lf 17180524552) (lf 136905372803273) (lf 136905372803273)) (lf 3408153)) (node (node (lf 22542605918217) (lf 6715398561528040243240) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 13690994764) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144045712696983726) (lf 891813892295540772) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3490139)) (node (node (lf 131953073684648) (lf 900814488306450476) (lf 131953073684648) (lf 131953073684648)) (node (lf 119311374647496) (lf 16846094344) (lf 119311374647496) (lf 119311374647496)) (node (lf 66528440377431) (lf 118760544010310) (lf 66528440377431) (lf 66528440377431)) (lf 136352529055774))) (node (node (node (lf 4765048839) (lf 16913031292) (lf 4765048839) (lf 4765048839)) (node (lf 94905178124558540946620442) (lf 1135006070465888308) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15906709733) (lf 1130533264412213352) (lf 15906709733) (lf 15906709733)) (lf 9445872513899808129212)) (node (node (lf 10551960982613777399822) (lf 524318) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377215173) (lf 13690830912) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224444023324234301610) (lf 101166210138124) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3326247)) (node (node (lf 1400875) (lf 7896107275837910876200) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 1135019264605683788) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347177) (lf 1044953871812460580) (lf 141303419347177) (lf 141303419347177)) (lf 3211625)) (node (node (lf 11363716799950764785684) (lf 117659287601196) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 2056413) (lf 17181925388) (lf 2056413) (lf 2056413)) (node (lf 140204444672215) (lf 1153055660864077932) (lf 140204444672215) (lf 140204444672215)) (lf 13087653934))) (node (node (node (lf 9887797121270128132100) (lf 954855485616750622) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4094074925) (lf 139650057355316) (lf 4094074925) (lf 4094074925)) (node (lf 7449927751) (lf 129749619949576) (lf 7449927751) (lf 7449927751)) (lf 141304359002353)) (node (node (lf 88255274414891845003001860) (lf 1135019264605519902) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044231) (lf 1080980466318344256) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091621) (lf 127555697704974) (lf 139104396091621) (lf 139104396091621)) (lf 3506491)) (node (node (lf 11068532865973856059428) (lf 138549740404776) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12544308438262509879316) (lf 139652339056726) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329415253) (lf 1153030367398641702) (lf 68727329415253) (lf 68727329415253)) (lf 3252619)) (node (node (lf 9002857885867424759956) (lf 1135001672419639340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16980353237) (lf 137999715794980) (lf 16980353237) (lf 16980353237)) (lf 9372058511608756486326) (lf 112163272884288)))) (node (node (node (node (lf 1597575) (lf 1135017070347386952) (lf 1597575) (lf 1597575)) (node (lf 100617327796375) (lf 112161863598126) (lf 100617327796375) (lf 100617327796375)) (node (lf 843877) (lf 138005219573878) (lf 843877) (lf 843877)) (lf 141303956185305)) (node (node (lf 14295670933) (lf 954858784151683102) (lf 14295670933) (lf 14295670933)) (node (lf 12819292335) (lf 109963377180726) (lf 12819292335) (lf 12819292335)) (node (lf 66528037642313) (lf 127555697704968) (lf 66528037642313) (lf 66528037642313)) (lf 3211529)) (node (node (lf 100616656707719) (lf 136347495694366) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044953874296258756) (lf 9371864833728054919240) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 69826438291503) (lf 1071957876451164182) (lf 69826438291503) (lf 69826438291503)) (lf 3211601)) (node (node (lf 12819226791) (lf 7527082324569524437036) (lf 12819226791) (lf 12819226791)) (node (lf 119311441649815) (lf 9298239994716249522262) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641074869) (lf 1108015263054217324) (lf 136905641074869) (lf 136905641074869)) (lf 3539327))) (node (node (node (lf 11074183301) (lf 14362894422) (lf 11074183301) (lf 11074183301)) (node (lf 1116994424628740264) (lf 1116988373153349678) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1990851) (lf 1130534361642156102) (lf 1990851) (lf 1990851)) (lf 2056427)) (node (node (lf 117659959222406) (lf 1144013269854748702) (lf 117659959222406) (lf 117659959222406)) (node (lf 1663171) (lf 9298113876334496874550) (lf 1663171) (lf 1663171)) (node (lf 8855486620552901755048) (lf 140753058463752) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522841)) (node (node (lf 1333088032240467976) (lf 819747495453573160) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 59928820162573) (lf 139651667968076) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856913489) (lf 1062950678135930916) (lf 62129856913489) (lf 62129856913489)) (lf 3440993)) (node (node (lf 7717953587) (lf 963864884029161516) (lf 7717953587) (lf 7717953587)) (node (lf 136354006204616) (lf 138005084798984) (lf 136354006204616) (lf 136354006204616)) (node (lf 69827109511223) (lf 9076861042636729712710) (lf 69827109511223) (lf 69827109511223)) (lf 11275624488))) (node (node (node (lf 108862792450183) (lf 1135023667417153620) (lf 108862792450183) (lf 108862792450183)) (node (lf 2056381) (lf 112162266251316) (lf 2056381) (lf 2056381)) (node (lf 16443613413) (lf 140754334580840) (lf 16443613413) (lf 16443613413)) (lf 69826975227967)) (node (node (lf 417827) (lf 131948912050206) (lf 417827) (lf 417827)) (node (lf 7822338331541218279556) (lf 1080976068271767616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68727060930637) (lf 140750776483852) (lf 68727060930637) (lf 68727060930637)) (lf 3359023)) (node (node (lf 7181033515) (lf 112161460944936) (lf 7181033515) (lf 7181033515)) (node (lf 1513271053890756680) (lf 9372062994310682837068) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1153054011731837160) (lf 8781713118765142343716) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3359083)) (node (node (lf 99517816152213) (lf 139649520484396) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728715) (lf 138004682096654) (lf 1728715) (lf 1728715)) (lf 136905775308983) (lf 107214463828020))) (node (node (node (lf 25840603750407) (lf 783720896249823262) (lf 25840603750407) (lf 25840603750407)) (node (lf 1548469) (lf 963869282746941492) (lf 1548469) (lf 1548469)) (node (lf 6912794663) (lf 101166075904008) (lf 6912794663) (lf 6912794663)) (lf 141304291885304)) (node (node (lf 125906229502117) (lf 786462) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 1080981565829988416) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507057627309) (lf 17181638670) (lf 132507057627309) (lf 132507057627309)) (lf 3440961)) (node (node (lf 11611234469) (lf 9371900844932887904296) (lf 11611234469) (lf 11611234469)) (node (lf 119311307415701) (lf 17046683744) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528306044981) (lf 140751985229862) (lf 66528306044981) (lf 66528306044981)) (lf 3424633)) (node (node (lf 1499191) (lf 810743596881182766) (lf 1499191) (lf 1499191)) (node (lf 2072797) (lf 137999850012710) (lf 2072797) (lf 2072797)) (lf 206716307161204) (lf 1597504)))) (node (node (node (node (lf 1597587) (lf 13691805772) (lf 1597587) (lf 1597587)) (node (lf 7010591510958326464662) (lf 117659421818926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942147) (lf 138001863278660) (lf 942147) (lf 942147)) (lf 9445854497302812360920)) (node (node (lf 5838659603) (lf 1116988373152940062) (lf 5838659603) (lf 5838659603)) (node (lf 175926223028284) (lf 918834385984782390) (lf 175926223028284) (lf 175926223028284)) (node (lf 108807751488355205487820840) (lf 107757508788232) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178765)) (node (node (lf 127005338427527) (lf 1135043453861691422) (lf 127005338427527) (lf 127005338427527)) (node (lf 127557845983428) (lf 136352864600136) (lf 127557845983428) (lf 127557845983428)) (node (lf 140203907735727) (lf 140751985098774) (lf 140203907735727) (lf 140203907735727)) (lf 3490133)) (node (node (lf 1433773) (lf 9297969755648862617644) (lf 1433773) (lf 1433773)) (node (lf 9076798002144061571222) (lf 1135043453861691488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298276040563618513108) (lf 972886384317087812) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 13086752798))) (node (node (node (lf 1006706695) (lf 1597536) (lf 1006706695) (lf 1006706695)) (node (lf 499755) (lf 100067638165556) (lf 499755) (lf 499755)) (node (lf 7852597349) (lf 16846094416) (lf 7852597349) (lf 7852597349)) (lf 14020088513050675347516)) (node (node (lf 18790645768) (lf 954863182198259742) (lf 18790645768) (lf 18790645768)) (node (lf 55531042086981) (lf 1080963973644025910) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925227) (lf 140753461166088) (lf 1925227) (lf 1925227)) (lf 3195173)) (node (node (lf 12416524455) (lf 11274813480) (lf 12416524455) (lf 12416524455)) (node (lf 120960038027460) (lf 9150539935839179931724) (lf 120960038027460) (lf 120960038027460)) (node (lf 1657386792662171728) (lf 1153030367264423972) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3539297)) (node (node (lf 12148170899) (lf 112161729380396) (lf 12148170899) (lf 12148170899)) (node (lf 761883) (lf 137998641561612) (lf 761883) (lf 761883)) (node (lf 69826975031351) (lf 1108015258624950352) (lf 69826975031351) (lf 69826975031351)) (lf 1116999921246863400))) (node (node (node (lf 4899282953) (lf 1117024662070427760) (lf 4899282953) (lf 4899282953)) (node (lf 1466539) (lf 9150503893848021368884) (lf 1466539) (lf 1466539)) (node (lf 16443547813) (lf 1130538762373087342) (lf 16443547813) (lf 16443547813)) (lf 141304358953199)) (node (node (lf 1466531) (lf 13422362654) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 14227767360) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 1108015258624950284) (lf 68726792233005) (lf 68726792233005)) (lf 3391797)) (node (node (lf 11745452171) (lf 8855355982071061905448) (lf 11745452171) (lf 11745452171)) (node (lf 14430150867) (lf 131955623329876) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 1153055656032239652) (lf 16577896691) (lf 16577896691)) (lf 3211631)) (node (node (lf 134702859493557) (lf 9298113870836938735660) (lf 134702859493557) (lf 134702859493557)) (node (lf 1810525) (lf 1130531059751780372) (lf 1810525) (lf 1810525)) (lf 140204310323383) (lf 107214598045750))) (node (node (node (lf 82814444134824463330082835) (lf 918828887084204062) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 2072765) (lf 1135006070466150452) (lf 2072765) (lf 2072765)) (node (lf 15638257831) (lf 1044925280483049480) (lf 15638257831) (lf 15638257831)) (lf 3162371)) (node (node (lf 8412490009117514285188) (lf 17046683678) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 131948912312384) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127393965) (lf 738671708118220820) (lf 139104127393965) (lf 139104127393965)) (lf 3547567)) (node (node (lf 15906349229) (lf 1116985074618466344) (lf 15906349229) (lf 15906349229)) (node (lf 8117540287063797563540) (lf 138555109113976) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329169461) (lf 1153051258119880742) (lf 68727329169461) (lf 68727329169461)) (lf 3187075)) (node (node (lf 11437260579116744491030) (lf 9297978763947629002798) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510338079) (lf 1130534359494672422) (lf 6510338079) (lf 6510338079)) (lf 136905775554745) (lf 6442999872))))))
set_option maxRecDepth 524288 in
private def p24357 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33fc7688ee11a76114c7664ee380f6018c66543999a860e647718ee91dcf34c42a8847d089e3b9a778c4c50a093bbe10981289dcb0aac01582c69dc73b8c7728d249ddb13142944ee59a7a3ab47724eeb8a8a11e42944ee39a863b8c774cedd1a613b8e6a1847f0732113c7718d309d9b0acc7664ee7829612d2772c4771cf13b8e0a18edf896a153c6a643999a863b7c1cc4ee1858a0cec6654edf9db2350276ec6191a993b6e0b0826485e70c441794e7f9cfe1c0a76cc47d056a0c4c17943999a8a350c69e83991a813b3601c8ecc9dab034c23b81109d8f11fc7214399808a3b3c030869d0de21c4c15683991a4a3b1c6a58eab1daa342a76bc6171a993b5623f8e431a613b4e1d88ed186ce0ddc1638d3a9d8f0e646928ec7042634c2763c47f01b605040944399808a3b3c030869b0e621b3434e86f10e260ab406984770732352c75581111a1607dc7634ecf804600ac0138ece9d8f11dc156869d0de21c4c173838901650e6623b80d3008a18141cc8d0b1da21a6c763873103ee1b340884ed180c202e4011802b1d9f33fc69d83770566114c766c31505b50e6623b83991a62085405a808119fe3b2e0138e789d8f11ec23b80d3055a1a5c34e869b1d8e1e0437887310a961d0c38986cd1a8e3b2c260855908413b2e15680d308ee044417381f7071217aa763c47701a60ab434b869d0d361e0437887310e861c4c36682e7021e0e240c18ec70bd53b263888ebd021d3b1e21985590a5210842608d469d8b06640934ec388ba3b061ba82da9d7f001c009837903ca026275ec7310d993aee7568060872710f4251439187260e441ee4eb99ce21d3275bc6450a0610cc2cf43a38cbe35321d0c3a107a20e8a70ec0551c393ad61af839e9d67157c22e84389bcf0acc6f34eb183fa012a757c2f9061e128c2208d3a9d5b00a40128cca9d5711cc1c582e6844f1cc434d4225844a09641134ea9808e018c002404b81a6012a753c6c91d4b1dbc3534ea3872e0bd2750c00b000e02ba74fc0070161012e235804b022117fe2af85ff0bd507d615a82f083e307d412981f09d3b030431683fd052a196c6ee80cc9c1301547044e9b84da09a4135899e816f0f3c1e482990ccd02ce05b8013016517062e88e3e8b53119c21f855b093a1d343bf876d0b81168e143850b87fe3992213c5a9084e168a283c50b084a141a74cc7890dab1d9c36a4e9788d2128a0c8c15103213a5623081029d27157c22e85a09d230a5c10f4e8f810202c2746c6f10ea91e4e04080988bdb18cc31886768bd317a421785ec8ef3080c3c986e98ef21ba21b0c3610ac93a2e06e815b004139e60228e78802b005421c4e8988ee3a1e15682e49d0b0ab402782e69d0706f41324e8181b6121421c46bf8d7e39fe3c086969cfb37543a64e7b9ce21c5273cc2ad05ca0184385877f0d2939de186830117551c763bc871c8ac710e431a856307b939d623c84b48f07093c37987910dd51a363c1868d0e6a103a3bbc28505451a3e34787768c7f09b431f4e7385560b12170c2ad05c139c63bf870a81db0344076463f8c5618fa737c62b04e218fa736c2ab08820c1c1624e6b8d461b02734c17904c9399e2ce864c9ccb39642074e6387da0b2c19f4e618c66101c2f086669cbf030414680a3019938ce1428e329cbb16642c484389cb709cc26f86429cb30a9472bc73b0e7a1bea72ac63107de163c3284e53871e394639286ba8c9f0fcc3274e4f8c621934327855f08ae10e2342c0050d0a1a0a726c6330b8e199c1e885649c97104432e8e499bb61cca723c0bf0e6e1ac63bc86b09c8b0a6c33542d588a60b52721c0db0422050c0944e41888603b271fc2990cc938f61bc83b08833170c20c84a29c770fb41a14e398b2e189271bc1bd044138d601c80989c6709b41524e31810202d2335c6330cd538be1af83dc8ebb1dfc3ae4e2d88c200ec16c4e2b8e621c1a714c7810d7d389e23e8e1e9c4b00dc0f480989c47065c0c982649c4338041634e1f856a0bca70ec2b51c3938661ff89d08d73386435c463d8c5618f270ec48b05e504ae06d812a810b02140574e1b810202ba70cc7910e65385e04a8091004138561f6837e85ef0ad417b4e139c0a1042708c2b509160bda707c0db091604aa3adc50d0a7d1a8e3b786a28dcb1dbc3ad46938d261b92706c6310c9d382e3c087029c13122c0944e078eb61dbc38247238f221c8a369c7850da538166f187348e4f1cf439347258d1e1c921a2c3f30689380e26885429bb310846ec87008ccb18cc3324e018e061e043a747638aea09c432046e18ec614fa25ec6e10ef21e1a25dc4bb084612f23c7c423084a14923b2c4810bcd1d8e3c787910ec51a4634887649bff08a412f819c9bfb037406f82648d8b1b143bf87009bf718c413e84ff0ca137e66f482a09bef073c6fac6f50dbf1e1436f4df3856e0ae41ee4df186b60e3a6f7c1bd1bdb056413a82649bd718ac2ba82a10c7e37a66f186f49bcf117416d4dd58efe1b12296cdd5054d14ae295842d0a591d0637982a08dfb1a4c37e46818d021d0421046d78f221b5a6f2c35f0701378e3c287829bc31bcc6efc7910d7137763ca86bd8e7a1af26edc7910f1d37663bf87409baf0a946eac78f0f221bca154c3ff11f50a9e154823d054d105606083ff050e0332209c4150772104a6e9c283054d) (q (ReplayFast.packedGroup 6 0x350463d809f05ca02d41c48395072e352c68580411a62077c0fe8713042907f60fb81fd1a4a04fc77941df813e31ec05a82e5072a352c1cb8d0b1a622fbc2f885f31a9a35240ef8d251d621b1c3c08703017233fc1bc81e5076e109c18786451a7635146658ead0556110419d82c483bf036c02a848b027e382409382091c46077c11d421588ce106205ac2e518f634c405a80431dde04fc69240b59a620b9463d809f0746342c05a82f5042a352c2338ec900a6027c71881f70422349406981110d9e1bc43aa84a31d5e10fc20d8d490c2a0eca17ac0b518f6027c2f882151a9617cc6a48e3d1d91085605a82e50746342c0298d3118f608547188ec8816b0b941d18d0b00a634c415a8c7b013e1a5c34e869b05ea1e0437887311a4a1d0c38187550d9a034c235811103ee38c405a8cff0016009c2ac8d4b097e128c757843b087e11046a48ec11a7512fe15a809f0b6217cc6a68d49097e34ec1878ec2897f027c1558441058a1084250832d097e14c42698d4508ae3a322acc0531c6233fc04f84871a8617fc1878d491a7610fc1b482c785560b1a1d1cd3105ca027c77f8d2508d60e8c6a58eb10d9e1bc43aa855909463abc21f84411a9234ec30a86ea8ab30e8c6a58c7b013e17c42f98d49017238f467f43a39dfe349463d8d3105ca02e467f84870c12027c23583b5061e34ec155844100560e8c71083b08747182404f846b01a63b4c38387310e921b34087804b03ee17a42f583a30ab2351c28784209da718247694eff98f634c41728bef01b60154245813f1c12049c05c82091c463ade0628cfe85eb1a7437887550d2e1e043818d3105ca0ad463d809f17de036c02a848b027e0bd47048127061e084c10481991c4634ec6a58d470556110401582c708ce12841b38eaf0a6214cc2f885f31a8a35346a4845702fe3ada76bc0d302213b2676b8cfe9d7704fc10882388eeb034c77b818b1d910b9669e8c7b008a0b94389c6f10d3a3aea172c09f08d20ab438982e488331d543ba84189dbf036c76f4efd9c3a0892777c0431dde036c6924ef9813e17cc6a481e504753bbe02180411a4a342c76fc2111c113b762448eee9daf009c0304ecf8ea61cc434d80609c2301547084e21813e0d9c1bb841b1a761284155802b1c413a3632285009c971a7474684a0888b014c2224d43856a014c1cd82f48ebf130428c84210ebe1e043a1475987fa392a2e3c7810eb1027e6a0809f1dae350a04fcd311a86027c17c85c69d9b33fc05c8d0a8dd70dd41d942d588a60ddc76640c78f221bac127409f9a86027c6988edd1a62350418985c6813f350c6988edd1a82350c63d8ecf013e34c40638d251a7a11dc76f814b19ce034c156803d17de08ec11c81bd03ee083c05682d503ba099477c81130d8e1e043818ed107613be66a181830316351c23c854b099a14a216ac47701a60ab467f8ef902261b1c36787810de21c0c3898ef71a8e11e42a584b50876114c69d82d5058d3be60c1818b1a8e11e42a584b5035e114413a81f29dbf031c02b45c58abe179216ac45308a20b5469d40c798f6031c6a041439dbe3bda063c0511a1634c40a18d3d007a187405c8cff1d7e08e46a4861d17de07dc1098d4b0ab6171432980c7018a353433d86770a9e1942768c41b1da13bde2378e869deb10cc294409f813e31ea779c0db1c113ba62eb8224870f0de41db438387060f2c1c34ee78bae0e82770c2b305b53b7e03d8ea50e1d3b6621285289d7b1c4477c85c288370ddc1bc841b1a753aa60ee823a9d4707941bc85a49bb31304271470b898237622e3c14b0e15111623e82b506263a8a179c2ad03fa3aac76a8ebd0e210b561b48d48813f350c04f8ee905e6350409682d50aa212ec18a8d3b089235247798d4c85ab10ec5f78d45088a111c6a48d3b1dea10bc6a082b3062a0dd425d85a505aa167c2aa82790c9d0bce77482f2883711246a443998b8e10e2179c2f31dce0e6210ec1411d51086610c821d04c90e6620b8d3d1a823b3c73c42f39a8a111c69d82b3073211f417943999a7a35142238d3b088a352420d84171a820114767831506ea018434e86f10e260b9c1c483b2813f350c04f83989cd30c4425b409f9dd2027c227812d1cd211f476f4e69813e3b6469e8ee1085a11fc6928d41025a34c411c855109760c5469d8ecf01a6352c2398045055a113c5f781f71dee060c14b81130d8e1b3c3c086f10e061c4c1628eab065a342c282820b02fe39a277bcef71a993bee3c087430841171623982ad1d560e2c38885c51df31cc43b94ef797de06bc11d817f02f206f413282990cf53bce322867c9dc3113c0968ede9db3113c096847b1d53154425a4e4381b604a23b6c77f0ed9027e04f8d40897311f418884530971027e76c8ee91a7a01146a2812d1a62390c692809f047211e46a3847701a607dc74487110e621b34089818b19cd1c2e77984ba813f04b46a082391a8a3b3c7218d2508ee034c02282ad03ee027c6a58ef5084a114c2288d3b1a92156c75487070e621d243668421022613043854ea9855a3b846a2470b9a8e060c2a58528813f3b3c23b80d3008a0ab410a8d0b19963bd42298d3b06760b14380877f0cfe1c2c173809f1d52339a77ac4b51de715546a64e43808a0ab406d847f1c8604a468582131a963aac38687810e0635041568ecf0172) (ReplayFast.packedGroup 6 0x1660968dcb1976317466f8059041e356c0ee8dc702660c146be8d9703b636da0eecd97025a01ae65d8dc50c3a07740358db6841f32ec17c8135025e371c6be80791b6e015471341dd997612e46d681d3861236fa03cccbb00d70c0c6df4059997600940968c5d00b201ac6e381d31ab603440978d7d1b2e11fc2158cfb1a42018c05c8d071b8a0b5430e8dad04760aac0ee812900aa36dc334870d0e1e1a14752807883a704b422a810101fe09d46cb81771a76348462e81d304ca083c6e2861d047134ee65d80b91b2e0784683406b997600940968c5d026604d46be8d971ab634ec02a80511b6e348467d80b900c619a4683870d03c21a8407d816700d534ee0bd81290846040407f81d302ee388c132820d0245076e02a848b025205ee0bd81db01f50b6618882d89a6318646e84d258916049a685c10101fe076c0bb8264813f027c7434cff837a0a5c1114ce788aa03fa665ce43024e040417a80fe98f711840804bef88c203fa4a7c0ef1ab50d1e17c830f1b5a36fc29b8718821f11ac099810e86830d041e683468e571cac389486b8b0610e2418c733081d1cbe01883350e5d1e46207868b0e691cbe1a987170e2a382c738872e8f0b07141b0478182c210e23bfc37b05b91dd621685008ee7113c25a4771866639b23a3c74706a51dbe3288e7b06a11d9e2a58e748ec70a641324761887a14e424e47579cf60d4a389c0310e251d5622482c68ea3029c173474b86ee3b823a4c94f014a21aa3a1c25104510016002807a8bf7185c3a145c588f617ec2e240059d4a00123a3c6cb0e091d161bd8de68e87155425d473d864e019a39dc2971bfd1cc619a8e728e5f39cc20b8e868e5b18441c2472b9c021c6238fcddf01991c6e2348e868e33110425043579cf60d5a389c3351cd91c4622c82d88e0f01ec753810e8e0706642428126825304fc09446ff88de1dd22d4c5f30b510876227821c8de30acc75942f3809e0bca377c2ad1d551bb60688e408dd718ac72d46e78c62399a065c0c10195033e06080ce81e3034407840eb81a203aa077c0d101dd0b0e15582c285930aac16440cd81820332089c0d302250436069810c85cf0ab4173410f81a6043a32cc62d0cb1196e316865a8db718ac3b146418c561902171c2ad05c5190e31586428cbb18b432e46b78dfe1ada36cc73d0e751b4639e871e8d6b1cf435a41bb8de206ea341c6f10d051aa637886a88d3b1bc434e46898e621a22352c7310d491b3e3b386d08d171e14345424f8f0a093a03fc78500fd130e3c884c2878f1e441e346cd8f221b9a343c7610d0d1b2e3b787188d431e04350467f8efe19fa261c757098510863a584208d571d2421046a78e8e108234dc74508410f1e39583c68d171cb41e3424f8dda093a0ddc6db03751a1e36c81ba80ff1aac03f40058d0e001233fc67f00091a2634480048d071a2c002466980923bda333c04f1da9198e06c8e9486c318d41b04651809e3a22327c6310c9d159631a856482cb03740b2464d8c66198a325c6330ccd19263198668824f036c093412581b60492195c2b70655040e06c81028203036408040fd81b203f207fc0d901fd048e06d812285af0acc16b42dd85660b72267c637099d17fe318864c8bd718c432545e98c6219220e3c0df038d03ee06c80fa8ab318c432842d985660b6225fc4871a8510ae0288ec6884f0a64730441b80aa383a20cc2b31c590ed61f98dfa8223097c12d8220816b11ac06980b502210ece299849c85e30f1c12782f10e5d0e8e2418e1e85eb0a5c6f742f18e7a1bba040c08100420fd4193834283fb082413241d5880e391205ace7d0945027e75c84a0809731ec025812d1a62027c0228eef1a79027e63d809f009634c45f7812d0266349405a8055091604a476f8d0b01723ada05acd4118f6027c0258d3103aa33fc69e8469055a0c1405a838905ce1c4439887730266349409682f11a9607f417a8ebf1a92156c2e181f71a9a186c11c42f583aa33fc63d809f1a7a11a41568305016a0e24173870f0ede1a9c38887310ee6339c17a81831dc50bd663d809f009634c409681331a4a0bc46a581fd01b6049c091842f084607dc2e1855b1a9a352430d8ea283fb012c698812d0be23be20eacc7b013e34f423482ad060a02d41c482e70e1e1dbc353804b0266349406d8d31025a07f4685821100a2048c0c18ee319cd02d605a809f18f6012c0998d251a62084405940b59a82027c63d804b0266349405a8ce7000e004c68581fd19fe34f41828469055a34c40968bef1d7e352421f805b05e2352c75585f30e1a1c443c087310e061a843a98ed1093a0264062853103aa388c0d78ccb02ce018c03542f18426182411c42db81b6084c2448124816b342c04f8c7b009604cc692812d1a6234f41568305016a352c755870d0f02016c1c586830e1e1dbc3538ccb19ce018c418800500f3027403c412981b604a409382091c4507f605c8c7a816b036c76e404b98f6027c05a830b1a760acc6a083051a7a0be469882f506ee00e416d843b0856108c22c845d1a8a35241788389072a0e5c6a58d0b08ce07f42f9855b0b861dc43b086cb0ea2012c24f8d250a6604fc02a8ec51a8d0bd66988c7b013e02d46a083051a7a0be417a83971a9a186c1da42f59d9a31ea172c0551c3d0b161b582158e6a077e3c2871a816b))) (q (ReplayFast.packedGroup 6 0x36b2640cc811aa604cc6944e4188be040a718c5cf080e192a19ec4f3067938b608a82249c47147c14d86489c4312240924e0f87ca1b6a704c151020e063a6a3cd470f0d37fe2898dfb852a101432e4def893217e26a4cd490bf1379e1378dd181c607426e6c45b01fd0b5e22b82d70a09372e1f586429b8f116c07e4dc58ba2192a6dfc3e1081536de22f845b0ab105ce0a881729b5b09fc70646eb87d61baa6bec6d30dbe35f26cbc245039d35f60b9824d039d356e2c885fe9a9b115c7784d4b87820dba6a4c6930ef9351e38e836e9a8b046c7484d438d121aaa383c4010e0d34ee144865a9a6309c42bf864086570cac1c7477b8db21dea690c5130cb9342e1e983429a0f11647704cfb9bf2190266fc6930e4132ee2d5809b044931762028432929f0a843aacde90c8512f613884bd0c811d4e37486ba8e97121409247279bb61972383c5b50cb51bfe2bc85f68dc3144c370865c8ddb3a640b744bd897a073a34acde30db515861f485730c8112e62df865a8887029c1014433851e16dc32d432b8e4e1e52189c45f01f90c463c382f18d1e17e211bc32b07b9089e01c8710841f00dc07d41dd813616ac11141d388aa03f2086c0fd01f6108c003812681df114c734407986b60bc202cc1dd04c9009e1b48754804732ec02c8d7d004e008c097820f006e356a011cd9703a632ec67d803f00f236b40158061044e1d4c34a8dd500b235f40118ed703ee03bc6e38441094617c411a8d9703a632ec67d803f00f236b401580610d2e38a401381c903c2253a077c0591afa32ec67d803f03a601e46d6802b00c21a546ea80231dae07dc6cb86971c52009c1a38d310296356c11b844d039203ba011cd9703a632ec67d803f00f236b401580610d2e38a401380591afa105c2358dc7068e356c07781c9004634c40a582368047105c65d80791b5a00ac0e98cfb007e018434b8e291b2e009c02c8d7d08d6371c1a38d5b01da059c34a8dd5004607dc08681830a96052c0d742e59ce2194216bc4330b49074e03c8dad03a632ea03cc07919bd083e01380591afa32ec09781331ab6365c1888dc680f3371403c8dc7004e00e410780591afa32ec0998cfb00c6009401f837705ae0cb4172869709720182172ccbb004a1a84036420f80b235f465d80791b8e04cc67d82f90e121a547388dc5061e0c4a0a4c42f1de901e601382d51b89009e6cb8d071b8a32ec05c802680d7118469d4027804e371c65d80591afa04cc37f846b1d9636dc01184831a42014c1cb82f6804f32ec1078db700b235f40a48d5b025e009c67d803f029601e4030806b0046152c34a8e7100b235f417283138ca236da172cdc50c3a0c4c25d4149804611540a4854b05c90d1e01b831085cb34c473a41c78ac2071a104c03708be07a4080417b861e1d2a0bbc46100760b720a0c16504c901660118485197631740cc8059025a049c0928011000e05042a58dc7026a365c6ad820d041205ec132817703bb13340b24141804606642428ed900460664242812d024e001c0928cbb18ba05046e381351b2e356c10682091a15050609682e5004501660118199090a01646e381410a960774172ce751a62365a0eec0230a963b6202cc023090a33ec65d805903ba0be418282e51b6d077665d870919bd01660118199090a32ec67d803f0d2a39c402c8d5b027a049c02a8db7060a1c6a02cc0591b2d04fe21984250b49016634b8e29197600a437681670886089c3a980230332121409f812700aa36dc1828469094214c40d740239b96008c02c8dc70e0e07746ad8d43088611941a384a09a871c1c66f802319761d4c1138cfb0e13009401f806083bb372c02c8dc703ba0d1e29b8dbe83bb37140ee82270ea61c1c66f8dcb00b2371c232802319761c642508dad087610fc01d8dcd0e120dd46db83471dc1077665d81dd0e0e32ec66f8025004601826a0c14503c6040269dc03b1dc11d1601280608e63392c030470780b2371c37fccbb09730c346df410f8316043a04fc4650a6e027a215c0390e890b6622982d88623052422a81db83c2040202cc0231b9610ac66f8059028235f42388cfb00c6062c38340599b8a01640ed8d5b1b7e0be465d8cdf004a10ac0118dcb00c21a5c70584b7062236b225bc44d0e61076e21580231b96076c37f8dbf096e36b40ed84b908aa32ec66f80250856008c19a80610d2e06ac70584b51ce611246e8860b1b9912de0ed84b908aa337c0118dcb197634ec25b8311862236dc69ec46f0e1112de0d584b69a77076c21580231b961bfe23e847f1b6e35f437f8cfa8e13009473c469d864a133a2fdc1bd044512e622a80ff006e341c01d8dad01fa32ec66f80250856008c6cb806b03c637342248369058e1116384869d00c110ae65d81dd807e33ea091c46f1cf101662fd8dd08047372c02c81231b8e07740118cde83b701ac6cb40238246371c0118007025a32ec0ed8d7d025e356c6cb803b006e36b4683820f1b6e36fc19a86510e1a3714705861d058608ec1b481e31b99083e65d80b91a4211146e241db88fe32ec62e81db1a4202e46cb8d071b8a04a430e8ea883b710ac6cb4123800e04b465d8133026a35f46cb8d5b007600dc6d68d0719be0c2c0ed8db7008a083c69082110246060c67d80630285083e05c8cba83b732ec6cb81331afa04b476f80b91a41) (q (ReplayFast.packedGroup 6 0x5ba796c5211e593f5e13c8f4b0ab13f56202829501993f4e13c859d07de156276fc2951dbd0c4624c83110ac13f461518de11f010c462b98310969b137c5a64fcf82be1cf27e6c0a7014624327e5c087019138561d3835f059638520f8c4570a0503e604980f903e13f266eb865c9e6b09dc79a4fc783d63ed407f4fc588b6140a2c3c1bd0b2a161c78e4edb8c6e3b6a7e1c35f074e0fb47e0c2cb06f93efe1f68de483f70a3c2028f0303f6033279bc6351e6d3b1e13c85911d8d38be1f68e2e9f7b16443368e5a9f7715a43404f5f87ea09dc7af44438b76110a7dcc26b05493c7e0828f1e9f6f1aec35880ba80ff06e403f4fb18b2e0fc47d841bf880a0a546ef8ddb037d371614c8dc49f6b07ac22f81ee9f6707b413280e1029e05ba7d8c0971bc93d2e0f6845b1e953ebe79e82649f5b0fcc27985589f571e5435e8f0a9f53376c7814fa785120a920c3c28b1bb61b340c380c682db05440b64de5875237927d2c5d104453e8e24b85429f430f641e7837e9f3f026c05d4f9d85d20e827c5c4791f153e6e2dd835b1ca7100c7294f9984ea07a40644f97886210d42924f95890a149a7c9c47f096937762d5809b1bb93e461b185c90b0e3d320eec295080a07746fd4ca585fa32927c7cddb09713e3673a84b51f1711ec3354f699ed232320ebc1d704c93e260de85d104413e1e15d836c9f0b10046904f838146080a7c0c4051cbd3da66428131196d2b0e7b48ac29eff09b43204f7d8bc219aa7bdc5911ef319cc72d4f778de60a9a32cc4f50ce63aaa0c3c1870cb13dd633685d1016e17fa7b9c4c902c93dc66f98e4e9edf1344322816f01c207b27b6c25b03013dae279864e9ed326040838a389bbb3c0c0eecddd019906fe78181dd0199037e06f81be9a170f246854f678c6e0574132418d8182377c36b818d018d3d960a8816e9ec702dc0644f618ce21702100c1b1018d061e126818704013d7e04980c89ebb01440934f438b3e07ba703ce0709c507e604780930041005614c81bd095e19c47a185c10ba207e4213851b0a3a088411180151d02007c0584f5b879203227acc2871daa3c2a7abcde1019d3d56142828711353b662118ed89ea7097c12a87809ea3097c12a81ec9e9f2aec05288c29e9b07042b24f4b83da07bc7a4c03701fd3d1e14182a48d6b02ec35a86fa9e8b13644e24f438382161c7264f4184ea3cd604b8f3483ab173c0ea41bf837e00820fcc5950c4106360c681f901953cfe1fa80c89e57177c7954f3d864a0c9c0b247819bfa1e041324f3b850e0a0c4614f39850a0a0c4fe4f378382099279ac3f101913cce1328dfd02ba10e2798ced51cbd3cbe126818e9e5b148c21c4f2b8bb610e2794c15d0d390e0e1d683829e4f100c0674f258a421a72791c0a908060332790c6fd054d372e26b8dca9e3f14340c7438385960e0a78ec4391e2204741104f1b83ae0602788c5cb0baa10e2734c3f51cd11cbe17d872e8eb318b43ac404f8602013a76ec46b1db93a961368ea49ddf0f841b741438092050a04fc301013d1cae183872a9d83165c7604d21852634821d9c4650765130e21f8eee821f010c08744b7805e12da061c62f098501fe061807e8377035c0dd468781ae1a1a781c4051e2112e614784b89d5709e47814dad87ee36b2698c45f1d5503be1f48d30806711f407740278066009a0bdc03902f5087623f821c8ddf01343774deb84da37aa737cdf91cdd071e0ec81c68eff11743bf4bef80762fba72dc3f71cb5198e01d86629e3318c413f855909f213a41ee836308713c5e14a8ddf1bb6101478880cd0b56026c1cf4f1587c60d342084f13812a0322760c1bd012e3b02788c2950cb53a4608a8e908973100425c4f0f87fa103a786c0a30829394e72980cc9e17100c05280cc9e13103c783ce490cb51b8614486e09e0b0cac32d4f038b2217aa780c26d0ac13bfe27f864e9df30a6c28f8664873317341cc4ef78bda312a103c4571d6d081610382450409071e04181c68eff00e43bf43b3887a0eca766c5471d993bd62628ef189061492777c4670be6128a027c04f013d1d462c785fe802b005c00a46679baa39c43a886669dd711047394e139c26190a6e6c03b1b993b8e24085289b9b05f46e64d4188be350234cc06d0d461a62080cd41020207841c04edf880a033a76ec43d0266128276acde10545349602a8d249da705bc768c6d50df131762028c5d1bba397a69ec3031a793b362418eec9d97173c1ce4ec9898a3baa763c66d0bfd1afe35f80ea9d8b39fc1614ec38b061592735ce6b00dd3b0611681ee9c8300dc7204ebf88f21492173c04505cd3ade2628e809d673acc75b4eb9885a142275bc6170bfd3ace228861109653abe19d830b1ce508fe1ff823e9d5b0a1c15146e787de09e43734eab83c603f2754c4e709e210e2753c45908ae0df2752c3e5129d36b63398dac9d4719cc13f83f71cb638342c18e8c9d3318dc26583dc9d2b0e841d2835f076d39060f48e409d1b13bc27284388bef162c2cd84388ad716c42b585f69d130fec1fe8afc9cfb10bc21185a49cf71ae42094e69819210ac1a04e6785d20c5a730c3d707a60e7a11fc0cf02eb1ae4207417182ea08fc0b84da387fa0ffc46e4cad9b4632b417f8db09b570c241838cb699473694651830d1b55396e13f85fe9c970d6c1b74e4387ee) (ReplayFast.packedGroup 6 0x36415984610ac6302402783938cce1d32027d0770902304c1ea80d905660f3c31b83db08c2158c6048ba7028e303c0d4846b025a18d4318804f182a1284079817d0b4230442f88392809f10fc0278c0a8943198c12b863104c2390460685fd06ea3d0a0d4c30b060a301c604848720ed05ee5d38bf117d6051c607812d04ae09847588dd50e9a06a425082f906160c146068c07181205ec331905300d512862618c151c8202e45ed42f38c6a18c4220830b0946130c2f885a1182906a60a38c0f17e204b45f58eb11baa1d343638e0b08d62e9c0d4817d18222f047578c0705e60be4182806b181a30241ba8ef1182a304c2f9849e85e710f45f88beb1d6237543a685ab08d60bcc2508ef1210714cc6094eaf804a10f47575081867639ca7e2c6370c623f12778c6370c663bc27e2c17d1f8941fe1ca85ee893f10f4299849ea0fb30f461682ff177541ee31886330ce90bce5f88beb18120bcc60b5079975e30c417f8c2082f711840bd50778c6e18d406c82b308c210e20f9c34d09ae07ca83ac44105fa3a5a839c46b0945000617d8333088e3a1c0008e72a0e30a1c13481b3053e0614379463d85120f9431e506f87c23c3a836c5130eb141ae13984d903e5322614b8c889d0b028c7db8e5e9bdb09d46f68f670a511b2635186c88d8b11dc74242c985921b140895069806a03c2833c12f193940268048a7a9c930ffc2088e491e0541961eb83cd06f934de64c8d37025e35a2783c3fd1e0d181630086050c0e36426e7c4d71b9d39be13484d91cdd36fe051828d02e91de60d987788c7b09b472c8f0e86d715cc1f5862b06b60fec6df87330e6a077c6f1836b0c8218f41208331078d1d5613684d90eaa3ee2831c591209941862798fe4a04f0a8c81386faa0bf0a6c3324e578826395c7d3505d9c92104a7f2c6731fc91a76274869c8b3313e42cc8558a0b709a4151505987f6103a6a3c0ef0afe351a7c4c2931e113c961168f88802b08b400a458d84fa163278cc1611e493b0613b8ec09c270fdc78c4d7d84de35f20f9c3e51c25037e13b81f901be07ca3ccc2930f311c9e1fe8727081d32c665083071961415e0f6842b03d54156139864090eb0ff41ff887492270ff41ff83fb1225414e1ba81eea0a30a1c785504f80a23a3a693cd270821411624584389b17058c2674c91991e0bf46484d879b0e0bfc6c54da79b4e32848228cb0a09b09e42ac4f079e0e1042393c7270e65412e1fe8d3aa093104c823ce57054d410e1fb85589b670eb418e42cd86360acc16684389b4f410c6d382ff1b65411617e8ca6a0870c141858d9e95a30f8c1f08ad090af0f941f08856a08309b47d3503f88b61422579c3e507c22bca81ec2891cc940ee36886fa90470f8c1f08822a07309e42fb85589e130ff47844f57813605d2799c1bd0532087a75cc4231d7135ce13a8f329acf09443354d4f85222802693c6b9019905d61ff81750199348e1438f5699133cac33547638c6606f43b14c879912348c0988135190d348e63b81331a45322669a8d67025e325a63ecd4f18fa04c409a8c8898fb31f40998d269a9f353c658812f1ae53dde6ef8f76a06f0f941f188eea06b0f941f18adaa06737a41535031885e108c2cf4cfb84da33ea817cf0104da37e2816c4110d72033a815ced5019d222e1428e331f72222a814c3e507c60f845a04f4383de157c7da8f42a04f1b6420950258506408e26f8ea49fbb262c1398a0e830b0a4406081848b0b16147ee4fa386963e8a810c2890e0f375c383501f886e10a42d24fe587de3f9280ec289050e246280dcf2314ed353672d8d4d1c85406622b8504a02f017c470501597de371c1a0501387de39742ff5011814a3edc78541859bbe1b3406380cb030a07fa7ffc12704493f360598d1b1e9f3f347a74f7187ee3dc22d0c45f0b4129c65388fff14fd29c62ba8a70825701440954cef8032070c02c4ce5880e1922636cce519de04d4636458d89f616342f540a9851a02a2642c0e31909403e6f48776a01b09ec79f500b87e209ec789408580a20212804c97d01c627aa538c57314e13f0613481ce88e313646f5443388d611c429e43c584da190a0c3cddb030e0f142194563890e158a7a2c08d1c951ba67c085b70d761ba47a24fab874e3f027c1c15104de093a7a2c1b31f053a4604d873a9bbb0a547d5870697370a5c08a8295080a3a446ee822083971b4c12781cb02dd188e2eb83a90c452d365a68b4f13de136c5cd4b4d969a135c7a24b4d969a27aa77fc27d1dfd401e13e85830bfd401613e8264a007116c2804ff58b9e3fd2800c5d10cd53ffe2bc8b8c9f5316dc7d44ffd810e07327e8c2951fa13f261448fc8897b15fc1f4808d09793fee1348fa6830f06cc0c34ff984e2372a3a8c3ef0ea13fde5bb8a210a262dc23bcc0a70ef13fd61d48eb4830f18b42db81869fe70a0c1448ac49fe3029405d4fed9bb63fb46fd4feb87e63faa7f7c09b0b56143439d4fed8a1a06727f5c4f91fd316342f44f7d85323df2435c3f30c9e17fc27484f910d515b62b6857708413f9e23e84389fcb163c2f44fe3822a1cea3bcc28f0b7e1de425c4fe1838a16141b04fdf832604422c9c5930b0a3cb2791c28d1e4531ee710874b0cd51d4e01d8c7a815302a420182030ea603327eec59308713f6e1e9833e9f533ea43794fd984d6)))) (q (q (ReplayFast.packedGroup 6 0x1ac027894b08aa043c60f804f0c6e18d406c849f068e087c29a8c2708f202d421c434781b2013c0878455183e0e6c1a384bf866e2f0a24fc6370c6a129c3dc8438843f127c3de821f1305127e25784a70f7e10e21a3c5f10c6e18d431886330f6a10e41a38c2c85cb0e4c60541458b422f12087c10f010e095c1e780c8824705f4284410f8736013c172810f066a255a087c2e5009e127c10483d9079e043c1be839b05be01ac091814506660c6c4a44145809e12fc0278209179a048c1b3806b174605145e3412382461154035804f0c6e18d4318863301b20ccc4a487b512ca0eb41d3843912c2256c23d84a70b6a19d463142e5809e127c10483d9079e043c1be839b00d603641728c4108aa17b462185a706762f122d3c6370c6a18c431989490f6a0eb421c8c4b068f129c33a42e5809e127c10483d9079e043c1be8367073601ac1728c43178a0cec4a483ad1ded0b960278209188e01ac22d81db175a05161728144821f013c24f820907360b7c0358631068e311c5d6804500562f142d38c41063625344aa8573021d169e0278209188e01ac31b86350c62036422a85ed18860cec2e285a68bdb1154271c6370c62138c28045c592c61ed44ac84390ae612a44b045a78c6225344aa8573187e254c30b8c4a8b4300c484044e38a9e312a1a3c49f09c60d1a2a2c54f179d048e22a806b0c6e18c45d18bc9005614042a281231795138e19a833309c62f022c0c2df0635138e02784bf83b6116c5e44347893e0e6c16f806b009e25244ac84bf068e0c6a25fc39b009e1ed4318896300d6252416f86370c6a036425f857312c20c6c22a821e897f127c02782091829127e1cd82df00d6013c5ee84e31292127c5ed89590632013c318896307262f8c2b989610c362f9a24fcbdd09c60e6c035804f079e0f641c28fa108be12fc24f8bde89c70cd45df44bf8c2218cc4a4896112ca0e9c4ad85c50b6a2f9224fc6370c6211a45df872b0a6214e42808be0892b078c7d085a68923186c2f644898c6a18cc24482130bcd11de31b863303323e5220ec1331809076e01b81da88332c8c2898b1c85ab19d45dd421f895210e2035c2f900d6106410f82d506060bfc60f42d5975a0bec5d4421f85f201ac20c821f175630741848c2e80d70be416a806b07370f6c1e7833e85ab087c16a90790736013c17c841d0976185c83e42d588ee0e6c10f82d5092230c223bc39b05f2013c23b841d097512465d78303187d107602783db079e10745f7833e88ef0e6c10f804f079e0f6423b87530e5a41e223bc257079e09841ec8597070218740f7441d87b60f3c27b834287370e6c10f8bb118660c0c620439b843e39dc5d68305185d087e20e84bf028e0be410f8c2306eb1064179c04f07b60f3c6e68342843f12fc17c830d06ea087c1cd813305e638745f942f381b2118423a8bf6843f17c420f907708ee17cc179821f188d11de1ea82b501b20f3c31b83db08c2158c624441f8be218d43198c21083e11dc615441f8be217cc603821f18510e6e60f90770906311483b8463009e107c24f839a883f1064196804f17de059c3a785c7083e123e260853309c5107e027839b9b9a310a1bac4bf05f2307c027875300d60e6c0f183751819107625f814705f2013c5d88ba917de1d4c20c806b083a125421e843f091e12445d98bb709ee165c4c1441d897e2ea483b8483176a0f5415a80d9079e18dc1ed84610ac62ee417c806b06ce1064196804f0ea607245f78167028e2ec42f7841d083e2eb429b8baf06ea2edc2f985810ed61b9427185a08bdf036425f8ba908c211d45d2907709062ed41ea82b5079e18dc1ed85631772051c5d880d305f201ac1b3907708c6013c3a981c9175e0dd45db85f30ab616043b48681098216866e68bb2897f12fc183830b175912fe0a384bf1761051e06c8455028d12fe1848c40895b18d4319848720fd128e015877088eb18dc31a82b52089013e09e804e85cb380423a4145887e11a474b87190be214c4172404f828a013a250c6350c66182423b421f8c6a18c410f4477890e0e542f2447588820c2c772439b887e311a1c9c6350c62078c30a85a0843f078c2d0417b868610620a3c6370c6a0ad47f3410f9d9e41d2027cba717e2013c6039077028e302423e8483181e304c10f90770906304c23e8c0f02f61d346ea810f17a10bce31885f10be6303460a8375206105ee83b847d181e0bcc1868c0a828f05ec0a38c0e85cb41ec60d417b974e2fc4182817b05e60b943a642f39dba06a66088fc50aa6306a027cbf1009e30240a38c0f08822e9c17f84770056010c096873102f714c47e28c110a72302a05ac6331f2d013e31b863501b20ad40278c0f08aa3f9a027cbf101b2013c5d38043016a305c23a82b5025a0c2c0bd8483182606a438c821f8a6214cc7e28c1083530c2c01580431d9d05ee23a8ba7005604b431b863501b210e422d80f518220bcc3a78e0b0ee2302a05ac2b5025a18dc1ed863507aa0f3c31984bf0736121c2b182f90bde179421d84ad03ee17c405a8c0e809f04b431a825d0c66098410f8147174e2fc46078beb08d605ec60b81a9009e301c25083931812121c2f783951819128622086350c661c6425185310be23f143b2908318210e4e23580430725013e5d38147181e06a42358043025a18dc1ed83d5079e) (q (ReplayFast.packedGroup 6 0x16fc1d5895a804f000c0248539000201e403584a31c161d3c76e8bf1004e300405a87610be6013205ac467009b300c2508bf88093000c02482e1184a0cd45e44049873601240918c24809300040a3839b0092048c627404980f200ac00081470006012418f839b009e18cc2208e6d0e02382c6ea874f009a25941708441009a000403c806b016a2ff4235804320e63b5c0fb85b7095a008a05ac441009a000403580d908ea117c62d84c300461284608404d800201e4001839b00d6013c099812318222ff401384a100aa1c0c62d802318b2119c2f9853709390126000814700f20e6c035804f1292048c62781331c3a2ff2000c39b000201240918c348093000460e804918661104001807906360aac1cd806b009e18dc31886330666128c58a880b12921c0470581330e9e30245fa802705ce30e461b84c108ca3eec1d9404980f2000460e802b00060e6c035804f0c6e18d406c8455009a30d422383331ce61c14372804902ce051461b8479016a10e4298880d1cea30f430b8318828b14d46ec404980023074001804d186a0ccc03c802b00d6111c739870108aa0aac02786370c6a03640e98ce7001e10e40248c3903c6302203cc00100f2051c5d540b58c6e18d423c84391052152461e404d8002051c1cd804d0a9e30f203cc00117560e6c03c8123176501e603c82b5000601ac02786370c6a03645d88bb51752120c21c845f176e02d45d18539087a1c4c705874f093a11ac5d280550e0502d62f98bb9175e12845d34079800601ac5d88ba917461c4c38286cb0a6a087a024c46308f211ec23f8c3718762fd4260855b01a61a02013c04f0c6a18c422f82090585000e1cd80030246310a001cc0b000230bc0a38c4105be311c02480b502ce307c5d0806b009e18a40138bf71de601540fb82131892000c3818c448007119c2ad84410556130429983b30b521d3c3a686570caa171c7058efb0eda123c27080d50006035c2e18331067218ec03c82c6804f0004617814718820b7c6238049016a307c220806b004e108c1718c45028a0eca171c1471882110403582e3028b1d3c705814485c711ac31b8633093a14c40cf8526804f051c620846b01a6110415582b500d6013c31b83db0c6a0f541e780d90ac6076c21c8c4917ba120c2ad80270e16311216fc04f0c6a18c422f820918160b0e1c98494816b0004617814718820e6c0358bc505be310c05a82c3188d02d605a8c0a85bf18dc318903e816b012460f8631067602d45aa8c3f0c36312a05acc1f08821684705874f0766311419d8c4b016a186c61f40b5938e13642a68b50809317cc6248c0b094230fa000c001178a0e6c05a82e300020124620835d02460b7c6218469055a01ac0278369041e0784605436988821684705874f1c560cec62383cf0c620f645ee838506d227044108b4109aa1aac26c856909390b7e0b382e300020124620844100d6310c16f8c45098214cc5e2833b1c0e168216fc0010092310405a86370c660b7a1aec44100d618dc319812318862f1419d85a10e0a1b941618167091e311416fc2e717ee04cc5d642c3809e34c4605404980020e6c22a84e308aa0004171839b00d618dc31a80d918860124622846f09820b0c21c847b08fe31245fb8bc501a6111c1568633067616843808e710d021b142ad85af0b7a30fc623861116ad0b0e0008c4305c60e6c5e2833b103d012600080490a92312a024c63708f218cc29240018c6e18cc000804908f2152c292404985c6012419983350736048c5e4404980020b8c1cd804905860134627847717f6111c03586510e1a2f1c70585a0858701241cd82df00d60b0c000804908ee0e6c02680b50a722ff40998bb2809300042a680490a6201ac62b8bbd0eae043a024c53100021534171804917b10b9e0cc84850a5d0b861cd812280930124397400187360004170812318b10b86170800105c602d41cd806b088e0ccc5da802b1ce61c047058e710e9e0b9c2aa8c6085cf2ed416f863318a20c6c23481330ec22c5c1738c1317fe17c42da848918bd0b8600082e30736013462c8333088e01ac3188bcb0062168438286a317ae018c5988b3509b201ba161c31b162500061cd82e305be0b0c000806b0a120134627853706362c72026c6370c62400a000c39b02460e6c17182c30a620b8c1cd806b0c6611241998b3710321d5c260844708de0ab40008e8705c21c0402684010eba1a0428c85bd06ba0a4c782444985c60e6c16f806b17920cd418d8b0e858718dc31a80d908aa0b0c21c881f06660cd422d86370c6214045e442c388aa01ac31b86350c6211fc24f85010a122ff4328870d1c162f24018833505862c3c73984a906ce11242cf8c5a8a130ccc29a8b30893f115403586370c6a0364298834706660cd422dc54517910b8e1cd86370c62116c611845505c63094280854f18590b8e22d8c23183e18dc31982e30a6214d475f8c26868f2cc4587881f094e10e2171c45b1846115460f806b17a60b8c38786cb068d0b8e02486370c6a18cc3288e8705c619a45f9846308e60e246138e811856149440884af0bc9116e60f839b00d62f4c087870f0d96048c6128539068f2f0c10fc33706a5048e31b86310245043e024871a816b043c1cd86370c6202d4612812388b6048a05ac10f183e0e6c035804f016a12fc4a440b58b02) (ReplayFast.packedGroup 6 0x348222ac29320d9050e051814288630a5478542b79ed204bc09a8d7a856710c42148eb30965006e15b82b3067e006c1a04449995e04bc6b844478d1a190a220c5130f9d107e1f4835b011a351a20ecdfb0f3219721cdc81f069220421c9c3f70b1e0bea1c2c2871f71006e21a84290036141215cc2950e4d02d66d58ca2816309e46ad401f87fa0ffc3d9401b87e6140a00bc26d1b95003e00b801f003602bc15c800f0f521fdc1cd84411bbe1f743f286f304d23d1a00dc00f028a0a642e8801b1c62192c1fc87a9016a1f7400f801701620e143fd80a51a36347c30a8e5a870b0a1c13482a10de6377c20e841481e708bc71640b5816a1eb43d8879b04e207cc17f87a28037003c0a2866d00361ea405ac84f016a09b413887d6816b0e6c17f8079072607cc20f87ee803719b400781450c66101c05a83a90756185c1c283b3073601e420787351bc6048c3ec881701de204a007c277003e005c224866d088e18cc21a84310852007c00b800f00360a642e8822d05c638dc0de80b1016a18340f68ccb01e61d8a223c0af0572111a224c455045a005c00f844888ab007c00b845505321126057844905730ad415c84070b9e0e9222dc3e51b7d115600f80171c6202c417184499f7a111e1cd87a9088e378422044478fee1f94130884e8883397c22082870fbd0e4e3d6880110b221841f283928883397c78587e6887f0eec729430587ca0bf613685a282470ad41598123195a0bf41828c9e887b19b477f4123856a0acc6ce81231b610cce40a88130f420f841c94145828a0ccc17f87f7103e1ea420e83e308770a1c0ba43938726414220fc28707662094206c0a502e905163fb801f002e103433782c3080e02c43d4827f1cb60fdc72184f51ed60514064441d814a20da0a2ce3d1a3e051405287c8828b051415a82b304d6168c1f183191019103617f83b308190cee17c833a881b1fdc3d483ff050e213c200c40f04da39621ecc269011a15e46cb82a287ab411c20743cf8d2a1cd21d9c3e507c620aa1cdc3ff0f510e560468e8487271ae4206438587ea37ca1bac77b0bf10da672d85530ab10d7627a8dac868f13cc6d64345863612342fc41a987e606a219ec05f017d0cee1db8144867302fc35886f705450b861708d87192d0cce15a801f002e0ae43388427080e173c05783a4866341440528fb685ff0adc15983f5067d0bee04c80c885e737a475642df85120b7a173c27f01910b961f98ec683df09e40f742e3837a0a647d242e199220c141858d8285bf09a438340a9836616ec05442d5856e0acc27f8344858f09c46fc80ee858718c41fb8df284c309b47a3425d87fa40f212bc2930e4d093e1448f08843f026c2d583a081e703cc08a8164841b0a6479241fd813610520f1c09f0fd505de04f817683530adc159833c82f709ac7ac4177828a20420a3c21506d902d620380b4828b0ad415981451942329c17d8caa828b0ad4159814506060c246cf4145856a0acc6d082ff1b5d050e1ff828d1a4d048e1858ca48203035406b824e816b0ad415c8eca813f0acc15a831880f3207c1a6884680d708340fe404f884610b4282404d807e0c34030404980c6050a021c27309b20f94321403b869a2c3a001c349069e2cc2000c003181600ec02780010ea611841e783d903c6076c1c080788077000c021803b188d010e00182e4807700ec000804f0ea6095c130856703de0ddc03c403b8922000c6254027845a38e2001c04f0002009c001803b1b9a30d201dc03b00020dd4179830f009205da01dc0030351009e0018001009e37345d98c11000600040278dcd17920094179817706ea41dc231806b00920c54627802718b212145fe81331cf1009e02780011b9a000c1ba82f302ee012418a8c4f075a11840ed8be100763504013813301722ff475d8bec804f011469e809f087e2f32001c003000241dc230806b0c6e18d406c82f3004e11e45d18bb5066e14d41a3402780020bcc0bb83750006009c026831d0c6218cc1d682d4804f0004179817706ea000c1878049174d000e000804f17de06ac001800120ee0dd417981770092009c29a80b5063a120c02140b588f2304a013c00300020bcc0bb804906ea02d483b8c0f0952009a05ac0b506ea000205ac3d500020acc06c8461079e18dc1ed848d00060c742b184d1009e1d4c3188633068605dc0248e390cea306a024c00108c200ec02783cf07b20402001c00120ee013c318863300060c541878049090a013417981771b6619d409180b5083a315a091c53918ad02d64af8337179d01e61798176809b000402781ab17dd01260008003061e0c5426886310c660bcc0bb8db30086009c33b8556808714e429a8c50804f18cc3188675179e0cdc598400389a200041ed83cf02f50006035804f01b2000c1cd80790002051c02480271a4a122c02a84750876117c3818e1d05ee0c7c1ca83ab008614e4026841f034a2de2026c53906661d1c25140439846314c6288c55055600ac1998e73098211b42ad8e2b10321aaa013c0490002051c001839b01b2009c611833300860ad431b86350c66120c21c878f0a9a315a021cbd517f6098c12e8c51033a062c50b4027809201e4001806b0a72009c5f9846b0266010c76e874d1baa3b5c25f81f70002051c1cd806b009e18cc4a48965063e12b420f8c2b12c2))) (q (q (ReplayFast.packedGroup 6 0x18cc14c8dfc8dcb376c6ef84050dca0332377c2750ec51ba613d81808dcb32ec78146c789121b161f883b31bc91ae61f985588d3b1d2c710864c8d3335d43228d768437086c10b826480fb01f4023867e800b011c03180048d2b0fbc2c786731fca13bc27285ff0c3e094c252836105fd19d62c78f788cd309fc821466784e640cc32145a1850e3ee42d087548caf0ff47e44651880e173c336829b0c95025e04b83e312ad025e1f089670c22025c80683cd89fe0ed41bd8340835313cc1a040978c22025c2ce84c304fe166407f8651050e0ffc11d8f3f010e0dec1bc83cd124a09a482d85490df6334c19c8d331b0a028436c81a908250f36143826b0a920f3402383410c8a34e466a8c9d1b1206a46c74475845a11d22e2c28d0b8903461348f588007034400145f784fa17da12ac66f04a9160614d858085c708b4171410f8602043a2ccc3f30b311956226906884c7096c13144ed89da3ca20e5c26f03950636145818c8c6f18c47b84475852e11d2223c28d0dd1098e1318446812f184413f82870caa025c37d86d90de6377c1438f0b12d20f7c31b8413069e252a32ac61107be09fc2ac84e91cb619447d6867b0b320ee449587bb04d63cfc79a80871eb208ec25b897b1d0a026c31b840709c62aac77e8e948ca3184413f82870b1e0ed432886f3012f416c1c28925012e3cfa328c61104fe18a44b883b9050e377c066809b1bb618442c783b520c20f7c6fd8f030a1a16ac328835f1f620ea431b837d07423874019862504621cec0d7465187720a1c6ef80cd014a25a2327c4071c8a0584271463b880e138c325463786be3eaa31ac1c50ac918a633687508c3b19bc7b5461187ca25ba076c631200900be0178e6b01d918361438ed51e4514b62968dfe8c1306cc7e045f781ba03642fb45fd8c9e1564305867a86d309fc1fb83688bef13fc0c045ef8afa15c421045ed87ca10322b1c22b0ac514be297855685e709b417986da8bcb381482c44bd858e091425e45c787fe397a2e2c0a31f35170e1ff839387ca103a173c3fd0cb900761fb82e6801b003400e83928a6b197429a84108b7b0a5c7f645b7814a344a2d7c6fd20b5169e2038ff48b431bcc1dc871e8b3f19ec706459387ca41622c6c3ff080a2dda1e6cd23054d095627283cd0c920f241e98e0d04aa133a1e6c25104b638341e684ce8b0f110471f45858bba12fa2c0c51f0cd515a62f0840706c211bc7224563822a38da2a7cd111a0202e464945499daa03322a2c62b07d21a2a0b0c1610d39149e1f182870a4b137c27042bd857a0f9c1b94519896a321a284c3fb0939140e2bc836e89c717742ec82fe89c309b44a744c384fe0fdc78943099c960c2478544c1842a0dba25fc4070c9912a61fb8e431cb612a480c44b7850e12b67db80cc86131c7435d41a9861206a221bc0630d321c22217c42d045a06f42178423086d12a613e90070b1a383427582fe8903120470684c50665128e262848305fd12861a086630095127e1368eac893b0f84207449584da15846f4826087171bbc1c58ebc801f003c64440df801e037a248c00f1ae5123e00790388917003c80941f9801e07e2244c00f0b0911de007886a88eb003c2c3446f801e3cb2235c00f0b25119e0078780888f003c7a94441801e3caa1ccc00f073110e60078eb6840f003c1034437801e3c7221ac00f1c2510a60078f10883b003c7514419801e3a32204c00f1d51100600785f68767003c70b4081801e02021cdc00f1d150d5e0078e808677003c72e4333801e393a17fc00f08710086007802085ab101c2e7864c85870c041ab810e856b08b471b42b387ca0ff4223421f87d2351a0f1c3e519f506a625b8e7f0e8905de3c182a082e33e0c37a414596de287c2898b6882471064509406181c605c201dc02b1d8a0182005c00b1d3d000e001803b16250346196834900762c7203cc2691cad00d6068844d006a350a00dceff0c1a0ed2007c7f7001e20fc0a282ff00f24122007c7f70036003c0bb883f074e06a4209873f0dfa21541448123054609a479a879a824706a4209873f0dfa048c75641a985fe0e6a091c00f04d23cd43ee409f9bbe376c20a821f1a75006e3d4801b106d007e1f28400803720fc201840905860bfc1d9840f0e66377c82888090f3e10c43fd400f907e003c0a2801b10ae007c207873f0dfa1fdc42a9041109d006e3fb883f001e051400f81a910460f52007c82f024610d42148437107e003c00d867d0b3e027c4008803100e0bfc2b985011b9e1fba04fc00f03c60bfc04f41e387c221843d6885f1e020ffc346409f886a10a4280800f07c2027c3d787b10f4615cc6e7409f850e36fc18281750fd20294213885a803720fc091800f06760b0c20383b103c6048c41f800f0586006c20383f906760ccc41f8123001e0b0c20383b1013d048e3fb883f0566048c42a42b385fe208a091c28908d60b0c41f801f1e1e1ccc39f8ddf1bb61bf42338409083a0ad4220812305aa3ee43e3412384fe0fdc159883f0736067c7dc81230f8511061fb843508520bfc1d5867b0882067c282446b8fee20fc00f8857109e1ea4234c2870801107600f87d3083a20c215ac2b51a7616ac1d0809b082a1ea2220ce0d0bd209e480f401b80f20b5400d441d9bb61f54220841c88cf34844234461852a39ec785445f87fa) (ReplayFast.packedGroup 6 0x182c34a477b8af20234777477184d21a323b6c579011a3f02355c3ff11e91a2634486aa8ed70f942088e050dd51d7e1f483c484830a1c3af407d848201f2002c241000917be12085ee806b090401a456d848215b2341c2410d0519fe120867e8d37090434d46ab84821aaa210c24108411a9e12086a68d030904340468984821a22342c2410d091da614382851131126e24d8cb68c7f0aec1b841cb9bc618ac1e281cb0c7d1d961368285053e1bd4315875509b2054473781cb877e072a3b0c27103e51d7e14188c0879f0f941e785c28a8712642a1475d893235246f34503811a140a346c2891bae348232ec68d0db514d629a8e328ac31584702849c8be703dc0f641fb852a18b40608ddf1bb607ec0634571837a08ac5cd446d81c604e42f98fcb1bcd078e1208405052a09a415286f31bb6197432d846d03c63a9429a85710afa1d7a3abc535208117a612d81be87df165c7e142ff87de0bfc2f4474f88ee18842558fe101b51d362e88dc507a218dc05b85c10a3a146c2048fe901b518de0e28ec289df18dc27784e50b93174c2e480da8e8f071423547418532176c335436386c63d3212ac51b04a91cc62f085808e53021c00e460999be1822254c27b019112066fa8608856319b416a8e4309060abe13f866d05aa11d420c84c509510ab6241852885571d0400e424b8cbe1202121c2cb20ca0cfa120c243107a090431683e5055e18f43ce4241855a20d44268243107a0ff400e80870fea09041588731105a0cb413f82ab04963eb4394834f10890ac61588f3508261cfc37e8ffb0fb50ac620980870e6a077c41682ab05620f841b64741807210ac6838668848320741f183fd04811cc615582b107c2051c24e4243907a1d041f08243105910a62038f7d0532178413f8763037a17ec11481e5090a066c1da8f3d0851090e3a083e3048620721eec66f1c86396c27282ff06c314742c242438e620d7c3a083df0486213413f863107721664429840707ba0c9427187a70fea0c9c13f8f3f0676021c192859906be12dc04d80a3073e0e941bc82ef01b60d840e287e28e831fd412083ff0f4d1cc615688348e5320744168fc3101d090e41e82430f4d1c0e80786ea855f0ac415780c107fe1e42345c0871e7d092628e82d484870ffc06082af056218ac1f2868b0e6a0e4a120c2b1055e103c1248733048609041e345e587ca179436d42ad855a02943d3424b86f20dec1a086451b51092615882af1cca09241258790855b1c0c3ce873107f60ab4158838d1e421ca2381c7030fe91cc63d587030ffd1cbe00e80390efe0b7422c86688e5b185430d85fe83df08b40f7471b811a1c6a395c1df06e11c7e19280da8e3715e41b847198b3a0ed2389c4d10ace19a2381c4030e063944828470d8dfa0e12381c2b1055a02941c64701822a08bc14b8fdf03390dc61b883bb06e505de144862d02a209ac0bb41ef837a07ba378c4f50cde390a10fc0ef043e1e2c1e086d909391ba65388a7d171615fc5cf430f84fe0fdc2798fad0352342c1a18e6907ae398418783a4831b09b43158287031a1d02327ce3f0c9d1b1e64a812f1a6514d637d86d90de6376c14483fd07ca14d475246c5846234e234ace030cd1193e25f80b2801b0034363463b801a1b1231bc00d0d2916f6006863a8b0f00343274569801a15a2293c00d0b0d128e00684a289c700342714481801a1202254c00d095110be006842e801f003400740df801a037a247c00d091d0b3600682cc8917003424541f9801a07e2244c00d0c6d11de006848888eb003423b446f801a11d2235c00d08dd1106006846a886b00342204399801a0e62214c00d0869107600684288833003420e4409801a1062200c00d08110ece0068400867700341d94081801a0202199c00d0de10bfe006833a81bb003419940db801a0bfa010c00d0041036614d82990249003606e81ad0f6e037400685530aa21c32006c00d01ba036c06c86e90aaa35fa06cc00d01ba149c2a580d9025e31bc2de8cb881b3036c06c8d2919d216f46ab46e9801a149e06d80d91902149c6bc812f1969149e09a813119150036374852701ba036c06c8555001a321a293c0dd09a206ac3d287131a161c04381884b1036149c3e2470381ba06ac38187c08e271ba438980dd0aaa036c06c8c870c3631f2389c6e90cee0374374855501b2036c3f982a710961bec36c8c870a9a06b43898f7d04711c4e41d859310651c0e40284df0fd91c0642e87cb09be209a374c0dd0dd21c0c2a5870c8dd3036c06c86e91a5a33ac2dec0dd034a16f2374c0dd03561f1406d816b18d204bc66845bd83161f3206ec8430fe6037441d87a5050e212c75285bd09a21ba206ec7a501ba20ec1ff827f0e021f84333ce5f1bc2374a2fbc4d90ccd16f61f287550f89037642887f30512036c06e85f70a261f340cf87c50f4a09ac7dc8fd10b7a1bca2fbc7f310a20a2441d83fd0cba1e543cb86d90dfa3c548208fb91036212c2fb87c48b7b16f43f0460d84d21832006c1ad06d209fc00e81e5001a08ea185ccd51b1e0cdc6cc40b5994602d46de830b195d1ba606e80d90dd11c3e6b590671a711c3606d80d9056d1c2e6ca8d6b026234e2383cd771aa204bc659470587d61382381c0db01b236046ae812f197d1bb613986eb09be1bb215bc2b71ed234b40998d548e03)) (q (ReplayFast.packedGroup 6 0x1bcc37a83530142027428b85151bbe376c36f87170e2a033c82580750b5a1a14340808b01d215dc0e8453f87fe14b43f582a7166e178437986fb080e377c36c8415093a026c26bc7d91655104611f80350a7e10443cd83e305fa168c13584d68f370f8c1a6876a88230d3444a88fd11f21f94208476b85fa2dea370c9d30d1309ac2d1455d9b7e2aaa29fc23f006a14fc3df83e30aba06ac16088ff13ae0ffc3c0455d87c60d341608b7c8a7f0f8c01a834d047e157444a8a2307fe0a1c378853f1cc9157601a823f050a1574244c4890cde151c721455d84fe0f8c1a688f907fe36fc7328aab04d609a44e98a6b0126007226bc1ab13a90d261348e648583411c787423f847e00d41b88acf15d2233c2e187351bc61bac3fa423f959e00d41a4855d1b46135c57588cf14062b1c344823f09de0eac25784190e5e399a11fce4309ca09fc14a83e315ce1c9c11f8175081e3c2428a851700ee01d404d809d0e6a16ac2d681df05820e9c7ce848a8583396c3f88adf057e0b02344caeb052a0f8c393823f02ea103c78485150a2e062c03b8075013a1cd439c86df03be1b3c575867315ce16b413f83f707c61b8479a8689148d1b863f88adf057e0b041b445d384f20ecc2ff45858b223e44755861f0ba610222aec4d70cde1f8421388cf1516397c05186bb0d6202ec2ae83dd15bd1576337808d148e0d861b08e5a89af00d41b8cae5069a2b3a01ac371006a135c2ae83e3142d14fe135898c89af00d444a4371806a280a160c01d0ace021c1b940358a7e0b0401a837107ca0f8c59a83e107c6135c3ee83e107c60ee41ef827f0b0a2cc434686e104d2134472a8a588b0b418c7d884d10dc22cf226bc3e3166d0dc601a87fb06e110460d5888086e30dc401a853f09ae16141ff84110e7e1bf438181ab13ad161649088f10fca06ac44644d78aba0a1449088f109ae24721b8c0350a7e0b041b8855d87fe16121b8c28511fe0ff422a84110e7e1bf4381905b11f23dec1ae8878806b1fdc3f980350a7e368c3b54035919e1e6c29f8da308221ccc6ef8fd5013a0a4c3ac87b7031201d403b80c10a2e1454316873505821f6c2778f7b03be1b4c56f8a47011a0d746d68f79136613442b3826f1f060dc41b7816f0aba00d23fdc3fd0b090b0682482c10fef0f8c56742c18a7e0b046d187db0ed72ba4567876b0feb06ac4d9479b8a7e2baa160c8cf052214fc6d184110e66377c3db80770fe62bac78387590316145c28a80cd013a01d439c86cf0e6a1b7c57385ad0582291c1fb827f0d1306ac4d9846d035a24fa160cacf0fe23cd43978adf057e36946b68da1035a15543cd83b6857f0b0415f86888fe714fc3ed47ef93fe0b8c4fc47ed87ca2cd23f5c3ff0fd3199c54d47e787fe199a3f2c2852045135e26b8ea4891309543378407097e1224672453fa09214fa2c2d047082114fe29f90350b0a2804507889107fe10443b587331316377c72f89fb084e06ac1ff8a0f141619f40f98761047a27cc066809b05c51f8e72f8a888b0b14fc81a87e108221ccc39a8ddf1bc6161421388cf052203345748acf01361bac4d981ab15d22b9433e876105c6291a2c2c53f206a1f843f144898b0a094424445418cda0b5229fc4070a821f942138f7d0cde143456787e107c6104439c869115ca14fc4d94541959e101c37887e51efa1eec1f1854081270a642f084071efa18cc0de87630126023c6f6839b090a02b43d345418fc2104439c86910a1a069c5738ae50a82126449f47e5959e1f841f187e388221ccc6ef8a8b1cbe233a3f0c3ff119d1f7e0d682308fbb13bc59547db95ca115457545eb84f2166c2f5453f89b614fa277c3a909de3f92381c26b0eed11de136870286ff144c572432987e20df41bf847706520cea2cacf910b2a036a194c3291b15040e0fc801c806f040c01b801c8fb30e9c75a4799880e109c34e42578a26095a32fc5130571191e3cc8d1a85f70e841ce8ea106be0bea275c4070cbe0e9211bc64709d608da3ebc3e307c22cfa3eac4071ef9114e18e831908a639d23e9c2eb00ad1b6e48386db12111f3e23b861e8f9b012c649812f1ac51b1e3638d648eeb365464e81331ad51806211877488ff046c0568ee88837349430b847f1eba3b9a095c41b0c2e180423f812b07411f2e12a84e301b6147425f47c9880e388a1b0c25506c20eca3d1c0ad01561e8a3e3c35f073a014c75a47c585120a0c46447c391e623f478088fa8f832cdc8378b2a8f7f0a241428a2688e70fcc247438b88e60e2a3dec46b0b0d1eee203866d1b891cc620387308f730a1c82d47b787fe40b20acc66b01da12140ac85288f6b13ac09f86688f67229c46d86db11b11ec605680ab00411ebe44b88a11e02227a3d6c3ff11c51eae26780da8f53097c78d47a7837a08a23d1c7a300411e9627f83b51c4a06022e4c59107690f2e2b9836e83af00040eb436580ce398419485c885f70f2c1b282fa843f023410f47a387361cf200cc01906ca08da3cfc3e10f3d13d672d866909ea19ea3d0c3e107c623923cfc3e3168507fe08381fe8aff15fc2b988b28f3b0bac18c40138026001c04c479b9a4a0c6a3ccc0b91a09050600c808302811e5e11d81be8f2315e42fc478f8a1a3a423c5c11b0e751e0e1cc905e8f0309ac732477f87c20f8c59c469581ca039c344460b891a) (ReplayFast.packedGroup 6 0x236a0f9c19f000a000c570827b03e60f8c1fd840f0e6e1ac439a81df07da0d943148f75003a159c0438f451fe223421b2c36507450fb6453803513e50e8e1f183fb081e1cd46f183a3006a283c3b08a0a8747235c7fc88da86cb17441f183fb081e1cdc3588671016e0d9406441f387c60fec20787370d6207cc1c0c01d06cb021c7f888ce83e70fec20787351bc61ecc01a89f303e62832194c7bf20b5098e135826913410016131800500060ca2195c2851cc90ca65b782d987c60b3e1fd83d485831a1c3534263800a0f8c160422384d2038c7ec824d0399086e134825c83e7179450741ef8b2207ba05ec0a50179027e2df832a800b000c04f80051d122bf41f18b09069a102c39b86b111ba103411e81f3161a050e1fb827f1f963fc2002c09f000600141fe83e304360d340a180af081622e47c787328287234c0a18a8e800b027c00183e304360754002422184de038c0b7824d0c1500161a683fd07c6234c3fc82951c923c5422a87b70eb216ac39987350e72281c2868ddf0da61a440cf8fd5136e026c04e84db1fc625042a18af90d0a0014524421b91ae02bc57b409f834a000c04f420b95d21bac4d9409f87c6027c57081d5815e233a094c729017502be14a840c813f2374508803515f902563138223044212c42528f5c80d3284446e803585221032001c0030f9201a401a8129013e19440ea83ed0a421eb404a841b015e40a473240af8b9e101c31983f1075202ba04ac7ad0ca202ac04a820b050e23bc47284bd1151082e81483ed1cc902562e781d5080e0d7c1f883a90b4e11041c0839d0f8e0df404a83a305b20b3c312820b0ad1027e094803500061f24034874d013e086c4e5826b08fd086e01a80690f92000c094874d013e0ff410d826b09ae21fc7d88797093a270210dc0690f9200d4094874d0006027c54d8fd111c5027e07c80ab09ae027c10d826311e21e7c28542d1869e104a131c3fd09ae39941f08b2a843709fc1fb8631052e0d7c1d4858f1caa10bc0278ea70a0a098c262819d0236086c1b2863a813f03e404f8b5913962d4c1f28754813f0ff433c85070156135c2eb80f911c60a9437986fb1bbe376c36c84151bf6127404d850d0e76046c08e81931656377c20a809b06be0ea404f8e610652387426782d105b21f3a23fc0f911e22a8c11fc3ff1e6103e6144828711e102ae2eb829704ee08b411f81bd1f221a1423f8edb01b602ac2378fb501f200840f6815f03ad1cc621387310cf9135e1358269132d000e3e48069006a000c0cf84d704d609a44d2887f132e36fc79a83e11381135e20d82a30de6377c47183ff1cbe2a6a20dc283050e22ea033c2871e61000e3e48069006a067c3a68067137e09ac59b84070bc2412400188e307fe0a1c0748e6501360f8426b4067806a106c3a6819f0f9201a44df826b1f4e238c03386f288371f24034874d0cfa109c20d83fd0512007c59a47cba06a36fc54447c980d22b3a3e2c28704d63cc23cbc7330e7e377c37e87e3070a1e5a20dcadd11e20a1c20d47c18b861ea670280428f2f21fc72f89a48eb7067c4dd43c786b20f1a340c26b04b9172e13f829b0bc21f543b1815f03361e9c2bbc0ad0205068614b8e8280d300d403487970b961d6c34081a10aee104a0d0c7c90cde068445e88fd204a2202340c1a50d011e6e1358880815f169c3e38019015d1e5e3ad80690f2e0d342094797806a23e41f187311e1e23fa1a9c3531fad1d6e82385ca8c173ff400e45cb919e01a61f183ff081e01a41ff80350e661cfc6ef86fd1cbe172c1c2819f134d172e03483ff0e66377c72f8a8a8b0b068c49b4129833e00d2034c3ff07c6103c823874d07fe1e6c01a85cb033e1d3409487bb0bae01a457544c78c161892034c7350da61ccc6ef81831faa3b7c04d809d01e61a144d98ae50fe2291c49f84db000b0184034800482530ffc2c280350e66019c39c8691033e0dc457589b315ca1f5426d875a80cf376c6ef827f0c620a5c329819f1faa37ec781867b0346026c28685ab1c86396c39d804f08ae046c09481930a0a33fc26382d700ce0cec3cb479b9e2a2b922e5c74d0b961cd46f18035033e1e6a3cbc3f101923cd412987968f372b94574804313651d360d280348d0b08b467f468189de3c5447c463787fe0e522e5c3ff0b0b0f8c2074577869a23e22b1c28b1c11152613985608a7f144c39344ef87fa23fa244c4851eb9106e5ac88f107fe007a1f6c26b04da2722095c41b0255090e1f68242886f009421b41e78cde1f2a0ebc1e703ad085e13a87a8810b085c042446d850e1f12124c671049110be2e58636882319bc3a64353852e158a11fc297085d03a61438548813f0ff404f408b850a0a1c44f4035882200d40458003047e0d4c47180e911c613bc59583e10b4609ac13489bf0cb2295a1a9c411011608fc50b8285006a000c59988e307fe007c59a8353166e411c3e083f704fe3cd452b826920b63f2437986f50df2377c6ed86df0d9e033c825818b035626fc23681ad12ad0d4e471866f084e1fa2045c08b082208fc47180e9860a2cd2045c411047e285c471828507fe022c1d580e9166212bc27786730b0a2cac52b83e1069103a63f587bb0a5a2cda045c41111c60ffc11f8a17050a206417c8035166614fc5988489166e411c3e08f3514ae09a482d85491f92))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac437a86df0de61b5c046876d017609340d8809b03dd061e44d81870de60eba1b0c66f06c1093e12a866f049e02dc2ef83a287db19147a542d78cf60b5a0e0c1c101b5097e12f85e887c706f413e85df086a0ecc2f943df853240021e5c2991c6e17ec244866a85af390c16b8e5a878f138c1b14323878641c20abc6830ad9030e191850f09a6055c06143af9d5a0a8c142889a84bb3e2c12e84b481ab035406b80c68703094c114437186b60f2a1a5c34b092e14ea1aeced10e050cd63388dc4865700240b24319880a030431683c71e2d0bd604d82f18b4e3d3a0b8c285036605c43814177836605da147cfa91ff5097613e84fb08a21562120c4050d1908fe18f847d0631082e6c48cd5066a363a0a1c0f9041608fc0a18005000609041fd8fbd05ea0974147801d1e6a021c25b80bb11da239435685bb0e4637c2147c8cd06562b6212eca8911761ca41984241953a239c6df8f350efd08fe1058143000a000c13b823f07f6097420d8241003e23bc6df833107be3f2a120caa10bda22ea11fcb49153a2b4c473824104da08fa105c20b028603e40028003016609fc1fb82f10cda0a3c17a8d1f0e5a346a178c0050286000c14782f505e228f44548a5f065710bc1dd8dbe85e30bc420d80d120b622ec47686f303661b3422142f1919a2a240548ad8851f2a744738a5b15a6028c1ff826901d1082e0a18003000a082c178825d08360a3a17ac0a7014a22ea178ca3d1152116c530428f87f6034413490371cc909763e588cc84172d2454e88e714b609c405183ff01d22b4a0bdc3e50789050e0a180f9000a000c79a817b11ce0d74466417b8c660ffc147825d05ea082c1f08ad102f6270212ec25d1bbe1bcc3999059054e2b42147cad30efe0f52127c66f04aa174c21182f0841710341438ace828700140a188e283df0a643358f1f0451050e001800503de093c59680a507f6050c105819f051e104a0a1c003000a07bc596825d02861aea147c37109ae03a212ed0511a9e3c2a105c003000a07bc1058b2c849f03e410dc66f04aa390c72d84570a8e149a0f7c00500062cb41958003000a07bc59690590e661cd439f8ddf1bc61bf4127825d0086086c466887f1c66067c449421ba0b21cd46f187331bbe0014828821b033e0a3a0f7c0f9000a000c1d781ef06570f9481b903501a229820f7c3fb20b21ccc6ef824f03de17443388ef9043622a444988cd04e20caa0f7c24f03de0e042f2905114890ebe5a48ad3060a239a1c0c38111510e8e2ed8435081217aa178c51d0a4d0a3e56b804313610976475905115ad00563388014849f23bc8288ada8437414401a8a0083df2b6482888ec81f307bc002800316962b7447880f901a210345318f350f3d07be0f7800500062cb404f80051535027e1fe828f0b7e027c1dd8f0883df097410d824f000a2b3c1788f3503de021c198835d8f420b3a178c00514ae001406888e2849f086c00283a307da3cd41d7835c8437001410d825d00062d1456982f111ce0a24002800307c6296c79a877f057205d41278513013616ac3428a1887c709fc1fe800500063fec13486f50df61a3436986df0db2286424e819f1672270c0d18e5512b6134411042f180060014569828904362d1412e83fd168e19ec72d856711ce14b450c819f138641241358fb91f921bdc29b82f084bb00143f683e28437001412e821b0f3e000c20588f0885f0a342dd8e5288172d2c79a8a6301a22b7212ec25d04360f841ef80050006102c33980b10cea29643bf87a10862377c3798ffb15a1102e10d8003000a2cb41d783a31e6a0fb61f688ed05be22a21f6cddd01a2297a1d7c7d71bba1e821d1c8cd1bba2b6212ec00504360f9481483bb04ba23ba04fc4b9014e027a12ec003000a2d240528431052a377c72986f30b6a16fc5aa8aa11d8229847fd8ada8437000c002821b169641643998ddf07da2b7210dc3af000a0e8c10d8f7b04ba0d76057824f0b6a23b212ec3a3000a000c12e826b0356270a10dc3a3000a000c10d835d09ae097210dc21b20b2093c39f85b50dfa3fec52f421b8436296a1d7c00500060ebc1f18b4b20b21ccc6ef83eda0a223c21f1c3af000a000c1f180af0c7a23ba1f1cb4905fa239a1d7c00515ba0e8e002800315a602bc466438191de1794476436b8b82083424482e2812b029c05288b8802b06f414c85d11ec200541168ef90a3614743a783af01290d960718f6485b3279c3818a30800b000c00282d907c61aac1ea434d850e23d2145c51d01b507ce0048007020500160f9800507c60fec20787370d620e02105c73702871ac40a1400583e600141f183fb081e1cd46f1820a83e7000c5704005800a000c0f941ff851607fa0f9c3e315c2067c0f98dbf119d0cbe30d861918f907ce4fd803511710016002863303e60bd40f983e300062b841fd840f0e6a1ce439b86910d62077c00283e3034e3cd41d1832f1f7a1bc400e80871c96159c33484d11fe2236446b8869069a150a197c3e31e6a0e8c0d38005053218cc13a81bd04ca056c1b281ab07da0cbc11682e3041a07ac7ae812103f10cbe1ad83fb00060ec433e8c4d19b61514197836b15cd0fb60d382990c6609d40de826502b63d9c07b843507da17ec71b8f5d024212140fc8f5b0cd50fb611681e10cfa3d8a1d1c8d1006a28121b2ca0f006a) (q (ReplayFast.packedGroup 6 0x159c80e84190baa12941a3872f13a209ac14f86f50dee1b7c358801d010e02ec04d82251a4a0c6c1708a551ba225420dcc04f06d2042c10d8b77203a08ec00e82bf0406266c4f6888505be416c37986f70d1e06e2101c2bf010e159c1358203053e37d410242bf807211741bd87930b4a39f4009855f1ffd081653e8dd112fd080e135829f0dee1a3c37a86df0de6021c2b39021037221c46f388ae8373376c6ef85671faa3c0c372809b0b5634945b383a1068a0e1a085c1ad009d041e510810712d5032e1d68242818727f44fb8447146d01fe2898a2080ef0f9c051828d095a02ec08583c10d5a1abc2d885b91bbe030c0ef80cb06da01d403b807f057d042e1f380a3051a12b405d83c10d5a1abc35b8ddf0d9a030c0ef877d0196080c102836d0ad601d403b81b902160afa027cae3009e2dc2125c22d04950c5e0718870861308d41d78a76855f09e4831859e855b0a843bb82891475081e13c829b0b36081a0cdc19b0e75092e2c881bd083a0d4a120c24109d213e43de84e30b160d8a120c3f3209a3c64239859b0a46161a103c58b025211ac71b8161023a0eca0e8c78508d5070e2018b668337041409c41579e4e2d9a094c3f30496058421a40e5853619b47f580e508ea094c094846b02c2036a094c66d0b063932072c42d0a461e0a06bd01b1481016627484f90869013e4e8804f00b2090447b901d1f721bcc6ef80d70b1a397c55440d784fe40747dc86f50dbe1b4c3798ddf1e7e021c13581290b1a033c066809b014202740ab8a211f9e035c33d80ab0bae29a4079896b0442038c18440d7810e390c72d84d10ace035c53481bd020607946a240d78dbe09ac21881d11afa035c07280630cfe064634f806c82af1634135868d16ed04a680e831680b323dc20d88f704fe090479f8087053209ac14380590cda3ef431485d10f763dd472185c114d2004c2b38583040e3a3c21881b10451016613f82411e7e18c41c883850dee1ac402c8129037a055a094c5e10faa0a6409441578faa07140e1846b09f2166471a83408253021c7cf80d384ca066c114405984fe09041c883850dee1ac479f80590852026c0944059872209fc1208f3f07ee29a45b983850dee1ac40438f9f0faa0a643188cef070a1bd436f85e1080e021c069805906be3a6415683a480b328a404c876d001206c402c40d3870a1be434886f50dbe1bcc36b8ddf0faa14342f08407050e03041358151032207bc0c7807700ea06c40698431039a3e0c2b380e5078618bc35c80cd09a2027421981568483013c597406589f211ca027c241122a09044f5826b00ca0a1c0278b9d055e3f4455f42af80ca0904143804f173a09fc1fb89eb055e164483181bd045a110426881ed146a0384221c1510e063b447ec42af973a101414389eb04d629ec068905b1f9203a45c986f50df2143404d85d70da61b7c36782af1fc61cec4be9009020a04dc05c822306131c4c0e842af84d6102451a404f84fe0cb43368fbd0c52390c72d8a7b1712013c157856707ce02341848b92848309044e84441837a164411685711fad090622182411fe609ac7dc86f31bbe11047f9845592322b142c68f30888323dc7c08aa8886337dc82d42418482110c80e827f09b601947dc86f50da610c40de8591045a02ac0f680e11fb20544510443191ee110c80e8fb90dea1b7c36986f31bbe019412085d709b609ac2c680cd0136102c079896b044229a2120c443203a09fc26d826b00ca18c47dc86f30dea377c3698241037a16441168fb303da0a5c0708fd902a228ec44d843114590906221901d1f721bd436f86d30de6376c6ef826b11ee3c2c120844114ed110e135806508860194336832d1f7a09fc72d8d4d0ea23cec2b382d508aa243446188af12060f9c04686091e89115676a82d6888719b41968d4d0b81019647b80650836386433389aa88370a1c7dc82a38dee1ac455480a3025101961968065083619ec151863104fe390c72d84570a0a13240d08a6888372744135840a84830904516406596e20a8c032841b0b9629a220dc9d107230a1c18bcfb90de6377c16bcf0b16cd0196143832d13a22dcc534826b09b63ee47ac86f90d223e8c5b387d50a1a14f42468b1b0bc21f5413c82990c620fdc79a87630e5e13342948165090a120c03287a707220c5a151c2d704d20a1c15186f31bbe110c228841b16e1114670c8e5f1355106e143826905461bd436f86d30346106a221c28704d20a8c3798ddf05ae0c8c510842f850e09a415186f31bbe03042178aa8864726444d58e5f01460c8a217ce5f078605c21d7ca2d1576278c0598f4f17d205c216bc3af052e09a419681c9050e18c4217867b05461bd436f83f704fe0b5c7218e5b0b12013c2b3845708ce06c47e581ce88832e545c989e3080a196c7ea8dfb09b616ac04d850d04423f8c4bc442f875e10bc3ea85e108822dc201bc27f07ee36dc01b4441850e09a415186f50dbe1b4c0e48199034608ec112809b01d2386420dc41b12d510be143826905461bd436f86d301a22e4c4f184db0442068c4bc441b89b608821d7c269075e102e51084098b1a2ddc3468b7084832e541208b92875f2dcc510828720b61bcc37c8ddf0d223c2c5b889d116ce0fdc26d8fa30faa17842038b1b049a2d741af83a71d320e741d1c2e90a510936143905b0dee) (ReplayFast.packedGroup 6 0xb0c63c402385f20c7430a81710096008c19b8cc5198602e463240238046354c2d48d5882e3038c4e8415b8fbe06b40accf610475006e4c084df003503b647080c101d904ae33885570c26181c25284ab0cca193412c825b07a20f4c2b287aa80e7002403981ab025504c648a80d1172504ae53480d9965e2b8c15386f51bc62dc47fc8b7480e7002406c80730a0e151c11d8f61046103b659489bd14aa2a6450a8ac90c5605c206cc1a7035a141a039c4d1001201cc0cf81ab034e05f430080ed026203642278501098a04ac2e082d5024a3d3c0598d0f1a1204bc639412b833e069c30b81591eba04ac47b85b716cd056630b8009033e069c363813081b30024039819f0356069c0be860101da134409880d9190e3d7469285a707e212a46d9822705c22ca44708a55164a2b241388f5881b300240cf81ab034e05f4076817f02b2036409381250026174406483c91dda19aa0acc17d190d04c64c0894312ba24cc142870481db134433e801b0ee634e46ca8135193901ce00485071d7206b42a381a50aa2154c6e380731ec20b5409280b31e9e343c68b8cc71a12345456181311252250c4388933127a05a40c5818c80e7002426881ad0a8e06942a885531b8e14c400d8073190e3d74692854f18da02644e880e314d1026669a82c31a5d01ce00484d10036371c3198c8701b2049c0928665002203147b98218809f18ac838401b9302250c49a893312fe0a146f54009809e09f400484ff07e63bfc1da81ab00e619ec2fe801b0c1e0264027800907e612a204cc04f034e09f400484ff033e0ed4104896b1cd20c746928c8680e7013c0048eff0cda013c00483f30952013c00481a700e608e41da8209038e25ac03fc4ff04fa06040ae825b1dfe19bc0cf83f31a1609746438e2102b101ce027800909fe01cc1da83f300fe0794254407f834e067c2548077853209f4104818102ba0f8c1e585fb0222101c8274073809e0024076801d1dfe19bc13e84ff033e0ed41a08d0b0ea611741e681810b4a096c2af81490cd50026027819f001201cc03b85911cb501de039807f11ee013c004866d0cb201dc571858d0ccd01de54889fd157e14b45624073801201dc37380ed00fe08e40e4804f02ce0fdc3978e5b1f3201ca03bc04f013223dc337801d010e002479a807f00ee0a8c15340778ffa2b545048b01152201dc57640ed834e013a03bc07715fd01fe03f804f001206f411685910cd209f40be81ec80ff01fc07680090dce07240278167003a069c27a872f03ca0824039cd8919aa34e401886550d821a8c105807281db013c03f8099835619ea03fc009053206f4027827d003a07cc0768f67011e056c010817907ee19a424781e50bbe04840884009809e067c5718a69001223da00cc35f1f3e0e92004c009003a021c79c905b0dee1ac455480a30175002602781ab11ee0024571840516e201fc2968fc904d227da004c00900322354027827d123218a43dd8f75120623a4457889b121a159c1f382851e8a16bc390401980122b8c5bb801d010e1eec1988b66801323dc5718b73009e0074043833116ce0fdc00c8407084e1f542f0850d165e00241af8e990a52120c275839d01360e9c1bc80bb0cd21acc268869116e20d2c58d4019950228ec134840880131ed4043833116ce0fdc1438631080e109c3ea85e1003214a404c8e7d001219a411b835902ee27dc514905b07ce40ec281417794d209345ae40dd84be1b9408b80a98e7a0082027c9d1009e03747bd80a881bb2b8c06e8177037209ac0c388f718ba2aa20dcc0a9009e069451b889b147627f433783610dce28b42e28a2882ef05dc1358aa91fa223da0bbc0a9009e05dc72d859b0b162ddc0f38f3b0e061bcc6ef82d711ed05de79d826b009e19bc22a40dd81ba013c085c1a51441037606e8151009e02a4127901d03ee09ac0e48e5b0ace2ddc0d682a70de61bdc34781b881bb037402780a9049e40747dc86f30dee1a3c0a881f704d6072408581770cd2159c0dccddb1bbe18b45b988f712d620e40608f031bf63f5406385ad0b66145404e85f90376124c21041778aa6013a0a0c2791edd037602780a9049e2dda06bc4f30cde095430e82ff04a21474332847b0aad030e3318340815306e402780a9068e10647bc86750ace030c4dc899b135627144ed8269036602341f381cf0dba1b8c6ef86d11e8a278c12488851f0227c2061c04f034a013c05484190372030c5258a4113ee22bc38180a30de6377c06b8fd504922a02061c0a9009e36b427286751ef200dc13f83f7037218c4061829d0192071c0a0826506560262061cf79083236b427284570ce60e64124851d0c9e3d3c0d682311a12038c4b540a98152069402740a9818606e402789ed1356266c4dc888501820a3c05489f106120f7470c839513b5030e02781a514d206e406e8b7701862c0451b8917158203040bb40dd809e0da40dc82350cde0954721854701ba0f747e640dd84fe0fdc73e80dd0c9e12fc1d88f4f1a25061e48b8fd11581030e13781b90186230c0c388d4818706e422380c3085e2a420dcc04f034a2b8c0dc810b009e104480e8f790ace36b4268867508320d1c13f83f704061cb44e8826b053e1bd437b86d30dbe077c358872f047e0074043820504460cf452a420592ba25cc15e89508407013c20886751ef2))) (q (ReplayFast.packedGroup 6 0x6e00d819f1eaa006c0038167009e18ac134800b065a002415286f30dea1b7c030867d201a09ec043823b193a33c466a8c19004a00fc031807102021a7c33f81b5018e0734218814f01c2112c017813503021c3c10e8d9480c309a415286f51bc603bc00388f701a22d9c5ae900b0f46169a00dc0070016013c196800900c2006c33e8427026201cc4428471122d01ce13482a50dee1a3c3798ddf0dea18ac06081c302ae04040668073125227b42ba8dee80e71b7c36984d908e2072c4bf802d82a600b2030c269048e0a1c442891501720a9c26c8ed28037002c5b8800711ee09a415286f51bc603bc3798ddf0036276c70c80cd013603442d389e2803709a431582a50dea03040808de301de1b7c36986f31bbe0cb42fb85a109b20ee404d81cb019e054c01689730b4e006a016c22300c200b403e8190809f001c039819f02ce3cec13482a10dea1b7c315800b065a002404c867d0466335460c8101193a33c40128063007e01bc34f867f036a02240278431039a1e642be80e10e1e00ba04cc007033e3cec13482a10dea1b7c37986cd058e403413d8087155206cc0e680e1013221c444d890305ea07fa04cc1b304d20a843798ddf0c560304063814f030213444a783b91cbd01ce79d826905421bcc6ef807308a22212039cf3b0016001c00480730cfa08cc80a8d392012038c238897e80e7001c0058f3b04d20a8437a86df0da60b1c0398871122a02e448184d91cde088c2b38087070608c480a901718ed01ce79d82c716e2168404d80a305e22aca027c2311f99002e5348ae3035a25ac0048b7503562744005901d0c56069400481ab1d360ab437c86cf0dea1bcc36b80070a620cb4071810b02a2072c26884d509ba128402788f7018204047c181b706aa1b2c34d404f8212063c2328138801729a4005804e803703444bc400b95c600240d581a5000e002c061807313de28e438186f70d1e342c00d86710a9a02d45cf8741053219ac2d585df0dfe02dc5c64073800e06ac00580c3003619c42aa854d016a1f54039888501a2278a039c7d50532001c0d580c30012038c04c8073050a1c0c16386f70d1e342c1a0866b0e823a4c2d585df042602dc5c58a710bea34ac0998c82816f0d0471d82d30e3d02d62aa8671034a06b40d582330189006e00581ab0036274414c80070356030c0718d391a16192c32482130a960ada039c1a5113601ae0688a2c8037002c0d58171000e06b40d580c30d89002e00481ab1d36069400384d10a8e154c27884e70a4e3ce415086f50da6002c4f783651471002e00481ab1d36069400384f10aa6151c27385271e720a843798ddf09a237ac005801b00e5002e2a981a50015013e0d6896a8047342c19a400b946e002c44d401b84e2038c0a8835d02dd002e0d285471ec227f40d2854705aa18345164007804606940d681ab0012056c0d581ad0016074c2a88555000e069400480ec8017001c00d81ab035a0694004806b02b602dc80e8e9b05421bcc0b88ddf0132198c6e380fb041e043409287750cee002c027807386462212005c00902b61dd4005807300be324c64b8307191d002e18f86030756002a027c00900d602dc80e8e9b05421bd43698ea10a9e013c19b80c8813306b40d28c871a4a14c404c8c6c800f06940d681ab0012001c2aa81d300d6056c11d8009095e03640394007834a06b40d5801b000e02d43ef40d980be32144e840b58012056c108810d05b6349408280b5047503260ac816c816b002403580b703ee02d205bc9b901c602da05ac5f100d6407474d82a10df21b3c4e880e3026e017c039831d0c36185469f8d611a1a03246af4007800e06940d681ab003602d433180fd08461094004815b01b208ea05bc9b9016e2b5206cc0090a5e186c18f807300be036205ac009035606b40d2815b003605ac1978676800f06940d681ab0012154c75c81771a4a049c00380b50636116411d8db305b902d60398711016905de00481ab035a371c2a981a502d505ce129874282db05cc03089f682d70adc0adc9811252250c4ae84771265031629880c482b309bc07184df160628e43818ed102d9052e0a5823a809f2d3c52e88e915aa286c54f80a3009d04966c98c99026635a206cccb1195503262ad838a81730c5c4424073965226f450a8b1108ee2b2200dc01b0047008c534400b80160892011c00901b1006e0398009035606b40d28023017215540e980c9003603b60358d390616038c4e240c98172152c0d581ad03a6155401181a500e6002425784a51ec20b54076812503ea25ac3e68d37019227440b58ccf025e319a064cc77060634ba05cc023034a06b40d580090192198c07e831301f6083c211800702b201ac00480b906360b8459488e1164e2c4456483eb05e502e600482f71c3e0c7c1cb83a70dd2326c68180b91a31056633886210b9e174417b831b05c203b2064c023034a06b40d5853112d629a4062cc6d190e274469280e30133026402540b794122c0c0a886ec803724a400d895c80d729fc4cd8a5d13ee11dc52540238fbe06b4011854b02b1008e3ef81a5035a06ac039815b0a9a146c28e823b14d22cbc21382990a62174405b802301f6083c003800b0192049c1c040238ba225ac0fb86330ca60adc6928211024e00440b2806b018a008c4e880e300962c6c02f8c6b18fe) (q (ReplayFast.packedGroup 6 0x2af40d8822d0281009e0a18003011202a447a8ae1004e01ca049c3e104ad01ce1828b6c804f172417283ff1e6a009c1f089d900f62e1a013c2570b4609ac4f44003800602240138ae511f201cc7d8876b07ca0f845c740739f6217245af83e10dc1009e04480a900e6000c06680fd004e024c79a8b650a6a2d8a049c30507c2095c5c04027804e040413a83ff201a024c1828667155904060a98689060a275207ec3ff0b920b9407e8f3516ca01ec4e640fd87c2095c2d1826b13ad033606680fd11fa14d447f40fd819a009c07d810104ea0a1479f808711fa23cc1368e331d4a1bd42688e6503be03f41a04101850a23f43aa888081f70f941f08908819b172417284ef11fe1e6c3464073800602a404488cf00e6033479a8af30cbe2baa066c27902023cfa039c2e50ca6009c57980cd04ea04c479f4027880e173c2d383ef06be0ea403987c7073a386c7138026819b0ffc57489b315be1ea424e4089811202a2064c8f9069e237a044c0fb07fe033479a80c901122b82064cf35024204dc064415387ca0f845b140c984ee000c79f8f3515e60324098cdbf04ee2bac0498a8a824309dc0018f3f011e3d7c79a82910c62030c27f83b50f4a101c0498121034e085c2cd858b03ca07a412d839b092231ec03f82ef012e3d5c02b40cd81f603345708f3507fe02260448b5a819b04c4066814f9e6a04de1ff82a70df61b641c9849d16c504c60668ae515d21f044d940cd84ee000c79f81211e6a0ffc066812581122d7a066c0031e6a0a441ff82a70de61bec6ef8ddb0db2033422f849d01362d942148f0d1549048657281019e6a0ffc080810b8e66042624e8ade8203000c14883ff1bbe376c066845f15d6026c0518429151503ee07d88f481fb0f047c340fb81f63cd446782a70dea378c3e140fb87ee000c13b8f3f010e3cd407d88cf054e1bd437b86fb03be1ac436c88f300060f8424e83f9078213bc1b6836f11f20aec2b3834f01760d0419f88df013613e427483d7078e138c06d82e9074903ee209873f0dfa031615388ce816b058c1d940b181f602da054c9f5015202c40d5889507fe050c0388f35016a103c50182fd0e7e1bf408040158ce2109c00a40b1828602a407e80b1018a0ffc79a80b5081e1cfc37e8109093e280a084c2a7141d04061c28992818b224444e88a10eae228a058c2771e7e023c79a83f51ebe17240589063020228741f083ff0b9236fc20787330e7e1bf406281bd045a0fb406e8a11070a265206ec29501b9040644888a3112e21dc3df83fd07c21e0207ec1431ebe09dc05482e51e7e3cd404780b5112a0ffc6df840f0e661cd46ef8de301fa04041718763041a026c02884150736282c021898a82030ffc6df846913f503f650781fd0fdd031608489fa816b0f941f08a2a8153050c05a80a904ee3cfc79a8087018a0a1c1ff801f011228aa062c8a1113e225c3d783e504da15cc3c385610e3a352a054c0a9016a06ac13c861d0f7e3eb427983f31e7e39a41a181d903ca39041938325019e040c239829d035a129c0908c8710ca21d449180970f0102d6054889101fa02d450785c30e6a077c5078a0d04ee3cfc79a8087140a04042b984f70c7e0d0205ac89107fe03f413c84f31f5a3f4c2b38a05093a3cfc0d48735010e0aec39540a9815219f405a80c51e82042c1ff8287003e2892085c8a1113e225c31e826d092a228c2b0902f111e109c1fd8768818b02d47a08a0d0152283c05a8a050ae6069c09240b581523cd433e810102160ffc1438131016a007c13580c5145504c614383ff0262007c5154131850e0ffc1f0849d1b7e103439f86fd0212109c16c8a2f0f82263a085c8a1113a21dc1f285f6820322441ff81008153050c054810b018504965068a0b140a24c43f0849d09320dd2085c4ff034e0ed438c82791e7e023c71281e503b201dc03f893110ca1f9c49740a987e6042c15784e904f219ec2ff83b3016e3cfc0f28a03024a0ffc0478f5f0152127450e40a98e661cfc6ef8ddb0dfa105482885c70136042405485ab0bc63c0c51940a98bf6089412d812101510496451889707fa0222086c3e10b45042e79a82791e7e280c44a8a1d07c20a1c1ff849d081a1cfc08686fd02150436399873f1bbe1bf42e384150212026c214410b870a263a084c385131104065068a05141e3f742b040fd800a280207dc66f0dcd03b605385bb071d036611685d10795033e1ed8fae81930a4c29f8ae4816f09e405b40c587c23992061c3f309fe0aba05cc68d16f502de2ce86e71f5a19ea05ac9930c7a265204cc5b51e1102261f083d480fb0f943aa899880f709ac34640738b2e3efa038c67307e602c2035c49d14c901861fd8283003d013e10081be808f177c2ed802f880202da016cfcf0c75001e0038ae280370c3421b400b875a0b2c0058e62800f29a4004800716e9002e192834103e2090a003c00b000e069c0d182691eaa0a943798ddf0dea27445b8875509b239bc3b2801b0772072c3e88a3b113603340678fc902aa054c023851100f61aa42f7401b84d23d5415286f51bc603bc3798ddf0eaa11c43b283b9113628a451b80cd0136169c03540078036001c0cf800b11ee09a4205400780162dc447b80070036407419682690c560a9437a80c102021bcc6ef858d019a033c4b589d10dbe1b4c26c802d0395) (ReplayFast.packedGroup 6 0x42a00dcf35119e220400d86fb0db2014448584ef093901461fe849d11e5009e24e90591201006e2368fb88023050c79a80270392000c7e7832d002209dc7af8f3f03f2046c0d1801b076e12ec6dd8cb300a20c346e1401b85f2006c1d8805199b633dc659843700b20784383401b8f621f4a008c0270392000c00883b1034608e46c840118392000c7e782771e7e07e47af8027065a004414d8ce5080e1484291864b0bb2068c0cc823900b201441db84bb19b633dc6dd8cb30036370a028c40705d60b3405884528023072400181a300210126364806c8023009c11c8011076e3642008c0270392000c7e782771e7e07e411c8f5f05d602140cb81930332014408f8f3703ae179c1d080b500920b340b08010810b08e43e980590136030c1f0886d02ea10ec1468936804f3cd4013405787f61aaa013c1c90006068c33e8057037a0724001867b0536033483d827907e6019401381291ebe3cfc0d08edb01fe021c0f2815f01be046c3d3809b0202003c1e983f9067e0aec04280bb096e1ac45708adf0e6e1422042c8f3010a23d202bc1c90006068c06680b30cf60724001867d047200747e7810304f20fcc0328f5f1e9204040b08057014e047c0e0405782c23f3c081829b00ae03f40ce83b31ea1040614d846b032a3cda07ec3f30a46121c1768e4505563f6a03bcda70e9201da066c1c9000619ec120867c80cb108c2128064818724ec4ba897718ba21ba05bc34109460c6a058c0b11f1902d67c980b1862a113c1a0408587c212741ad814680a301440428e1b1f8d004643a89670c22127439a8de3002236fc49c401190e6004443140a787da3f1c247811f03f102260de81a1000300040f6407f839206940014049856e3bcc0c182b7033201246348ccd026a3372024c049196e31c46548caf00fe32fa024c0891b6a33e46e48dbd06060122044c13519d6012c69f8d5d00ff0c04024407b8c8e327203bcc7519c610dc66440598eea339c387402787e606f41038fd68023010c1398026800700440018059015101c613b8f3e80b30164038828500ee3ddc78540779e6a016403d8071919e00d479a8af280b3050c03882791f5a16741c480cc8023000c054801100b201dc0a18f35201a021c198807b81f60b3a03bc14307123cd48068af3010e00d482c88db11a2024c39a873703be1ac41b888d900ee0b8c827820c80ef025405d40598022000c054838902860cb42e4871909fe0ed480680c30762069c0ec81e503d201dc03f80b300b20222008c0030152004403d409f959a0d3c583407b80f63cd41488f0b1bbe1ccc37980350a120f94579870313bd01ee03d8f3501f501ee82c87350e7e378c37e888b11ae21f402188da80233cd4054807b0522004400180351e160f846ef86bd0de61e5404f8fb913ba3e144f0409f95de3e1457a407b87ee02c40088591055e134413c800301523cd403d81bd045a07b407080930886220c44683e104ae221a049c8d711a2024c46e407b815203e434583fb014e027c03d86b51ba5027e45c809f11b9029e053809500f72aac43d807b119102c60018389002219ec37383b11cb609e407c8f3f03ca3642008c0031f7a02a4008829104f206bc09680b10ec608ac05a8f330222026c2d5843f02e902d611581bd04f204f408b811903da07ac05a81f88163050c1c480b3065a3cd41d8805985220fec01a80a51e160eec6648c751a3a338c35d84370e4a0c0c1c640119f7a0fdc13c83891e6a06bc09681431e7e02240de82990ec608ac067834309d201640b285fb00223a3a044c14307120ec40598089065a332468e8ce318ea10dc1a788f881130fec04a80a707aa0f8445f4005865a0012039c8ff0a2623e2013c91b0ac22412001c1430006022401380b115c201c403940b1804e022400180b701620ffc79a80fd081e1cd46f18b5b16d63c045b640fd87ca0f845c240b18162033613c8fad07e613cc1d883431cd20c9c192810308e60bb4253831c816f2b84013c003004e02dc04480a91f6201c40d5815307fe0a4400f8e6504d6275205bc003004e022405480b71f622b7c0388af303560a441ff80c1081e05d439987350fe22bac4d98ae91bb6378c31682e71b7e02740a8827320aa145c28a80c70af615bc16040b780e23ec4579827707fe03f41d5840f1e7e1cdc0d68087158e1ac419e893e804f000c04480b7004e053a05bc089000602a408080b71e6a033205bc29107fe02dc56f83e1093a05d4399809b1bb62bac78185ab061d040604480031e6a0d84066c1ab07fe2b9c5748adf0a9226ca044c8f50152000c0448fb1000602a404480cd015103f67c886710b9e092416a851b0b2a036c255861e819b06ac467807101f60334277840f0e7e1bf43818880819b3e44338824905aa06ac200851b035a0d0406d879917de12ac15b886c811323d479a8089004e06ac07d8285019a2224154891f04e63992066c8f3050a40bc47e4089804e236c46c8f3511a215cc13b83e51e7e1f84043849d0ac21cd413981df10fa0dcc27b82bb0681009e13c8fad06c20fcc27981a903563cfc2158d0b068607641eb8327064a033c0818473053a0bac2f185770749000e04480a90006009c57b890f028603341828b96819b030414282790b220fcc2e482e50d7217fc4f28b9902a209ac381862d0de61bd40fd80c70da6)))) (q (q (ReplayFast.packedGroup 6 0x50c13f8f3f010e00ac01388f30af202641e0877b0e421bf434983d881330f84134849d1cca1cd412286df1f81009e01582690392050c017827f1e7e004c04380a707fe03443dc828701d23a1437986f51cca026c36b83e116b6009c0418aa4804f0f841de8287018200bc0e48027139a101c50e8aa502a23e0c2f080f4804f0ed401381a71cfa11743a9823b012e049c28c402b828600bc13f8f3f010e029c00287e102121cd439b81df0d621a3c05d80bf0132010446888d70af21c6c3c88def0056125c2228eea813300bc13f81431e7e021c05381c90fc2042439b86b10176026c74280c515c2034c08b8083151a026455585790eba1612041c27f1e7e02c404181c51c6a1ef427c8340822f021c7428143005e029c5458109010e1cd439b81df0d623e7c203802f02860fcc2f087d5022e0d643bd8ade822f0e7c1d28e9907460eda069c0a7076a067c3da8e7d0a521f5454540c5839200bc13f81431e7e004c043838901fe029480883b11d1e344c148823b03462812058c29b0c66178406987d480db398c193810a80a304a408d873b0e8e01b2017c051005e02c457380c5050e0a0c045873111890316154801e816301440178ae700ae411c1c94051805e383c3c686fd079e0312017cb7f022e2ba4134814301621cc4028905b204e1bd437d81df1bc61b64017812107720f041ff877b0db5048624e890900ce2ada017cfcf080e042c06f85810bba17640174051850e0142058c2690162046647e81530b4502c60588269204e050c20386331c5e0c9c08580df11fa0ffc0338aad0faa153421340b1850e02c208bcae9022323f40688b6c821738541d382cb0f3a0cea080c3e5059d02de2b38de681670fcc01b8f3f05f6021c396814d190e01844344099934618dc4da409584fe3cfc043800307f60e24467806100ef09fc79f80ab00263a3c72184e91cb6115c1cc85831dfe00dc19683f70c620a642e08cef1d92128c21c8e35044a02dc117872d18fa01da030ce851515011e142801e804f13fc1a04023801e004404a83e500460264453402382860fd400783fb012a0f9420787351bc61ccc6ef80270022018413690511efe0f14452856709a20a6401183411a160d0c45682d307ae0c940238635051619aa04cc035034a02a204ac02701f6003c00888b5149e41446ef86f3034a06ac0548703133d02267ac833104ce1a2a013c00f004e00440448a51001e0f9400880af114d02261fd83e5081e1ccc6ef801120a218f445b4027801e00440a18027114e29445278ddd068e2932013c00f0022050c013834714d9009e0078011004e22dc7ac81ab04c5009e0a1800f00220a2401383e101123774542806914e5022645a88ad00d313cc0d4866906f60072013c011015e0264459400f82860fec1c481c9004e0f941388069081e1cd439f8de30dfa190c2688d0b001e19c40d68335046202cc15380951a35003e0a183f5004e09c41f283fb081e1cd46f1864309a20d0c1928d0b06821794034800f11b200d40d28a0c801f0f941fd840f0e7e1bf42f2841f03920184068905b118a022404582d30a3e003a034c02707ca04040d283fb081e1cfc37e832900d1040601383e507f6103c39f86fd015e3fec4674027804e03ec574802701f60402081c0cf1cc5009e0138143068e2ba40138143068e040606888fc81ff0fec24e83e10af208547a24027804e03f458680d1124103f607e88db1bba2c2a07ec0d105be247a013c14309e606a4334801d0576159c1bd802701fa2bd4068890a81fb03f44688ddd15e103f606882df120d03ee053814281eb06c40f74085810a2b9206fcb21069e2dea066c9090a122442001c1c9000501ce039889481870fec1ff88d2816b12047a340b1850a2282055c27f0c51029e13f861c811f09fc72184e90915022648385e51159008e0bd864109a2008c2bf4085869e2b1a03fcdfb2096143429b85ab033501b614c822880cb2bec0218af6800300047d940518506231a013c3e10a120d6c1624011802207240cf800280371c9c7848fef02e9004603f814300e2023c0138f5f04ee006c00881c9000601441f28dbf00ca2aac14b81bd045a3b6c237808903da057c010811b1a8a083415a809b0cf216ac20e86050eea3a7407a898480cb009c79a807100ca01441f28dbf011e3d7c13b801b00220724001806d052e06f41168edb08de02240f6815f0042046c6a2820d056a026c33c85ab083a18143ba8e9d01ea24b42d0894680db0f941ff806d20b21274558406d8e661cd46ef8de3008626a482889a280a30194038808f1e6a009c7af82770036004402881c900060a5c0de822d1db611bc04481ed02be008408d8d45041a0ad404d86790b56107430287751d3a03d44c3405180a236fc54a806d156d019679a8027003600440e48003015601941f2855d0392000c008801b004e3cd4055806508b6269c021878d0e1a2a2a032c0511b7e2a5434489ac80a30ffc1f08af313be1f1455b402791f2006c79a80fb002201440328057004e1cd439f8de30dfa010c153887c80cb072400180ab1102010c3c686fd119e098445e405191fa006e0a183f3002201940e4800304f2164435c84e904960b9479a8051003501b614383ff07c21274206873f0e1a26a2028c0510fce2a941ff849d0e7e1bf41c289a680a32a2c1ff85c71bbe) (q (ReplayFast.packedGroup 6 0x2a40688a028087010c1f08a1c80870a541ff80a90692280a01dc029001a289a014c00300520f9402a8143000600a401d804307ca0f3c13880570b460172035cd0b1e2d01761f2829115ce0ea47c48175056616ac04d84d11cc238ea02bc0af0b462b82021c3e50086015617e8a468087087c1828ade807700a401083ff008d00a614883ff0182000c0a1800d005218b401d8043004601a45748b6d14da21241af806d04d20ca47e886f301d23f248158aad1bb6026c050809d0a2e145403a81891e06031c2d581b70356275434a844309a20d046858f17074a0ddc70e81731e7d010e01d802907fe000c0a1804300aa015c036806b04d2017405c406b94d6294c22f834f20b901760a1801d0122021c261862d05220ffc0608003001a09a4194868d1fa21bcc82380e91f9240ac5558b1d1082028404e85170a2a01d40c480c70672104c0db805f00ba0c344b68683079a0374210803713a608bc0a580e70cf6355202bcb690ee2299a02ac00301a202940ee851314d5010e0a1804315c201b41bf808520ba37ea021c0a506fe077201dc02905220ffc00181430076010c015803902a60d24536403989e606a413f8347003a3eb400980391cfa04fc0408333061d00ae011800316b6299c1f0802a8087050c1ff8adf15d212740d483470e6a0aec57381df0e36291a01dc3ff000600ec0218a6b0006117c3ca86d900d5010e1ff82690d1a049201dcadf06fe0f8415c402982860034014803b00d22e02014c003001a00a401d802114de050c00683290df61b640208b7d00da0b445914041801a2dba01dc003001a008453783ff001a0ca4017c6fb0db212745b24029801a00840688a6e80430034575400f87ca0ff432e400d8022003c0d2800d015222ac1ff802f050a00a407d800f80220034535800d1156003c0cf802f001a26641358f59004100be0068a46801f0034001800f1155006603e8a6c801f0034054800f000600641ff82850053003400f8a6c803300640078003028600340448a6b00430ffc333800d133228fc533826b20920f542f0840701d20d3c1f0809b14a61f645324019801e000c006814307e60ffc25483d507c20f34532400f801a000c523400d801e00840a180190052003402b802f069a007a01ac0570ed2007a017c0210202003a014c00f0042087c18288f28043050c0078019004202ac00681108043003c13480210232003c0a183f5065a09a400c81c90cda09fc07284751fd6383421e8037003a10b42e68087002600a41f08b5b080e1eec2a082b10b7a386c764848505f60a041d5872d06720aac3858d8905c2346c020803a805307240a1801d010e0064336827f08ea17342168463087a00dc1fa8e0d1fd6039400782690056101c3dd8541056216f4764848505f60a041d5872d06720aac3858d8d1a720b840148e78805709a402b87691cc90086007838901a2008482380cc8043003c06883fb02860fd413480190cda09fc2ff801d0042159c04380b5013222fa013c3e10a120d6c26040218392050c00c866d01ca0e2403b400f8032050c0078021001b173c203863306be38bc1d4839d064a0c9c3e3800d0676120c6b38f3e8043008410f8ade80432ba400c800f0b9e101c0a181c90cda09fc3dd8541056211d421e87e1090a11e4059400f8042003c5704021804e00840158ae104e20f940a1801920b21cd439b8de30d6219042b3802f006a233c02181a3128a3fc405e808700be0e0c56540358286006443e81a3124e3fc405e808700be0e0c4d7402f87ca416439a8de3005e010c572402f90fa00d44c5402b804e2b841f2819f119e00d45014027803200840558ae8804300640108af30186103c39a8de315d203bc56f4021828619b4072809515c100660a18021005e029c5bc802f0042050c015802704d2029c02a8053004e09a475686fb0db21bdc35886f50042050c01582a9050e019c02a8e6508260ef41a7801916d62c7c7e7810a80ab3d6447d402b804e09a4010802f0392050c154802b11f603440338ead01d21bec04d86d9093a2e0c0418ab480570aa4045905b0df61b6424e8b60804f2b9c010c02f0286009c06b802b00aa0084029d04900a303247318327021623d2010c1c9005e009c13f81431e7e00ac058803700aa02442cc84c301ae0e241fd80bf05363f3c010904901920b2c73183d303460a9c1ea823b1f1a1bcc1dd831b0e4603b47088053190e014443340bf87f6050c82482a707aa032444a86f30dea0ef41dd83bf1cc60a1439180ed117a220414c8f830362033a058c3cd028501560158269004e00bc13f81431e7e0244043859909860ffc06887b9050e03a474286f50dee409c732833901361ac41de80191f9e068c010809700a2017c553810b152d00660e4802f04fe050c79f83cd006e024404385990986035c31981af0162101c7178325064e138c010810b0f8e00641bc82ef00aa036c259814d0f0a08d2058c0c1139e2a9c50f8b6905323e0c1a781b102062c62015c8cf005e050c013827f0fc23cfc043859901ae3a14015809104fe1664261863315c2101c1af8e2f064a0c9c27180210f8e0de43348e5b15161f543d88785094613aa015ce8502863fc405290110d5a1abc358823d048a0a4439186df0e6e073c82c84130ace0eec042838f1cc616ac1e98a8b140607447224027805e) (ReplayFast.packedGroup 6 0xae0018b748053000c5b8402780062d72011c00312d500860018a1a803f000c510401d8006282200dc003146d006600188f68027000c5b9401180062742007c00315510036685864a8017000c571400596ee000e013800f00260014144800300160044006802907ca0064541400d801e00140018013001600444ce8757133d0016008800d0016004c0018a8704da0f942d188b68007002c00888ab003e006c00180110016004c010826b1fa228fc1fe800d01f23f3c00e833b010e09fc2cc8069000a008c08d867b1caa13a420e86570f1e12da010c19f1331007e00d8003001a03e4034819f0026002c0088005134222dc1c283ff0cce1bcc5218ddf00461054828867b0136007c53c401b8006067c009800b0022006c010802907c22992014c68100250086001819f001600444cc401b801a22dc131810d14e9004e0088a470017009c009800b001a03e400d80291ff61bec36c8021071201442094021801600a47fd86fb0db2008400988f50b2623f2014c003001a002c0108013124224741f285f7033e2232010c01b0026002c00680f900420e240294021801a03e40018fcf0036007419d80870016004c01a800d12263fec3798ddb1a7616ac37b86b104d23f24286800311ea1de405d88bd01361e2a00dc01b07fa002c7fd86fb0db2127400988f2803700d4009c003034a002c1348ead0df21a443798ddb07fe03a404d8067001a03e400880030026006c69d85ab005201b418280210752007c5558aad152e068c13f87510b1e0d3c11884c68043004c00680f9005201b400582691d5a1bcc6ed83ff003634ec2d58fc90a1a000c7e780e90136019c008867b00422aac54b834f00f100a6005826907fe019c0688aa7001a03e400582691d5a1bcc6ed83ff003634ec2d58fc90a1a0304143862d01aa004c0018fcf01d2026c06881830f160cec00e81e316d900867f1878b04760cec03d401b8026002c13483ff01d2026c03380d1001a03e4001801b00822abc00fc3a900da175c7738eb51c3a1cec77a8d0a8037003407c801300060ffc0058269050e3f3c75686fb0db203a4050806701a200140c1867b008201b400f841301be023c00e8e5b1c86118c19d856706f20dec08f801a80270ffc00582691d5a1bec36c849d00ce2a9400582691d5a1bcc6ed83ff004234ec2d58fc90a1a004c37d86d9093a000c380819f04d23ab437d86d90df21b3c3798ddb07fe03a404d8003081e104c04b89cd01c601fc5af402180260ffc00582691d5a1bec36c849d0dea1b7c36980e90136019c068800d00062ae45c385d701e625dc0cf830513c22e44110801d09a2021c05b866880270ffc00582691d5a1bec36c849d00ce2a9400583ff04d2004c7e4850d00060044074809b050e3ab437d86d9093a003433d86f31bb634ec2d580f90c5a030414b819f1fc608ec80a8d39009e33540b489cc8027003400583ff04d200bc756400b80060694005400f833e000a005c0210016003c138801307ca18e41fe800d01f2000c20782b30e661cd46ef8de30c82159c01480cb010a00ac016819f136641ac55585c711ad00b6006867907ea067c018835f0752188c01685d70c3e0df411780ad00660e82018c065136d00ae00583e503aa0082014c00b043e000c57784d9033e26d2009c003160a0acc26c875a8017000c0d2800b15d2007404388cf00420ff4030400b8016003407c8003002600a45748fcf04fe130c2cc801d0b1e395419d84e9083a1e1406d8ae107521ec41778ee68053001400680f9000619ec57480239f9e07dc0c1808f1cb6390c00e8463023a159c1bd8379067600f400dcda919b61a6467b8063006201240894013919e2ba4001819f15be008414a83fd00060f8424e801b0e4e1cd439c8105022a1b4c36f86cf15ca26cc49f80e3044214cc09c400b8042000c3bc8013033e22e46ee80af15260f840058a8c8027004c010800d01f2000c011819f0016236c46b858f003a021c0d188690196232c1a7805f1c8e104a005c00d01f21184014800b013d00a62c780cb0109008e009836700421de41c48011000a003407c8003030619ec07e8e5b1c863bfc047827f006e159c231811d1f9e3cfc19d8e3d06f600f466d8d510d3236a4018844d0591004e56f83890042004400680f900060f8407f80230a1202bc46c85670e6a236c1da86690da61b7c13f887d09a213e42748f3f0442107400988691d1e03ca013c1a50005008e0468026800700a4006800311460ff4054814311221efc13483290df63f2436c849d112e008c034801f1141008e0068072800700a400188ab00760ff40148023008e233a011c02300760ff40148143001a233c1348fc900e601a447e40238052000c01188ab043e23ca011c03b0052000c0a18023116a22b445383e104ae22c401c802a80470a4c1fe8143001a23cc1f083490046024c01c88da80470a4c1fe80230692234a011c29307fa00340118349012500ee0148035801a23fa014c143005200ec0218055006a0c141af80a9079e09c41f283ff141a0ea4159840f09a201ac3994035805200ec02183e5052a103401a8a0680ab02a410f8a1c808700a401d804301520ffc0a1800d00aa015c0368a0304d20ca437d8fc90db201740348a2480bb00340918413069e288a02bc0a9028600345188a0700d209a40a28fc880ab))) (q (q (ReplayFast.packedGroup 5 0xc3aa4027800e3cd40134037806e3d6400c4039837a00e201fc12d00b100ee01780491bf2005a008c29f0de61b5c007801f0046158c00840178052005c027875f007500e61169056805f09b4139802e804b1d54008401b8022003600c800d0a1a00240d5801b0cfa01040038275033e019c79f8087003e003c051803e803700342868055000e09d400481ab034e067c0338f3f1e6a021c00c8025008a0074021801b0072000c81740458a1a00fc05180a5001e1f5401b403f81761ac4005802b0dee38ca012c4ed06d60b540308051004a13f41cc864d07f212b2012c4ed1a161934324839901ee0192006c0090356003433e803f004a010602a80070356067c37783df02f2342c03340258012069c0cf8024807f00240d5800d0cfa015400381a7033e198406c802580c2002c015801f001e0064153862b04da014c05186f30dae3cbc0c2400d80aa001c13a81ab033e017c76c803f008200940de82990dde3d9c0bc8ee3001900966578cd9004a33d40318167065a01bc35286c3000e07240d3819f0e96363c023804b089203aa01fc19f0356019c01f8c711982067c0d58ed900aa001c0d3816700d20114675804719e101166798303008a00940e4804d0d7e1d12026c12f026a33b467c874b06d61d9a023c007034e076c038403f8356067c0a48ed9000e09d40d38041065a01a401f8ca90052002c01182a70df21b3c02683570a52323423c849b008d01360ae84c5030232f40708539027501060cf81ab00cd00fe01f80070392069c0b3832d009a0c0c020800b0046011c38b8715054e016c7148e710df2043c74386cf0272105c078404d833e06ac02a806902923b6400381a71ebe3cd41fa804d0e960d5c0ae86ee809b335c012832d02ce018c03786a10d2e06ac0cf8d6f00d605f476482b7009a36d2035ccd71db20d041a18ee1064a0be4294870908f204cc6da40699d9a120c29484cb07ea0d0a02fc00704ea06ac0d3819f02ce01a46e04055800e09d400481ab034e067c0b380550a5619e402f806999c233f465f8063004a008c033832d1e7e01bc350871700d236046928db900830c0c0204069825e366c0f08d5c80cf002c02e800304da0a7c37a8de30052005c01e406584a23db2030c049003a0a4401a405f8cf201542958dc080bb00240154045807e0114679405789c2000e0018f5480ab000c7fb40538006041a003c003000d0026001800880a3000c7a7404f80062d32024c0031e75011e001876e8087000c51c404180060d4201ec003165d00ee0018b3a8073000c514403780062d9a01ac00311a900ce00189168063000c442402f800626e2016c00310e1) (ReplayFast.packedGroup 3 0x5c3c686fd0052013c1f4801b04d6015c75681a3005a0c44019400f834a001401383e90036002c02b84df0079000623780008007006c00180050016017423b803c8007006c0028027001e069402e801d000600841f48524801f002c00680050012009c0158367001200ea002c05d001600340038027004a00a40d681a5003e0a141f48f5f07ea138426883411a160d0c190802304ee00bc1f48005050a40bc009400597de0a1427084d1000a005433880110d3a1434095803e800b0a1415286f30032163401b80050cce0c6400783ab00710096013800d0062002c1f48287004900c601383e9001a00d42fb80308083)) (q (ReplayFast.packedGroup 1 0x6c0028367001200340078029009e005c3c486d5002201040038003045a002c00d826b037a0a5c13b8edb00010046004800b004e0d9c002800d001e) (ReplayFast.packedGroup 0 0x1200ac01383e90016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24357 : (runProg 6 (evenMask 217) (s24357,get4 s24357 0) p24357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h44 h64 h72 h76 h78 h80 h88 h103
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s24357 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4540 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1382 u28 28),(R Z5533 u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2394 45),Z6440,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3083⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5214 u39 39) u79 79) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1553,(R Z5646 u112 112),Z1553,Z1553⟩,⟨(R u113 Z2612 113),(R Z6801 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3318⟩,⟨⟨Z933,(R Z5292 u79 79),Z933,Z933⟩,⟨Z1824,(R (R Z5744 u96 96) u112 112),Z1824,Z1824⟩,⟨Z2781,(R (R Z7240 u28 28) u104 104),Z2781,Z2781⟩,Z3632⟩,⟨⟨(R Z1146 u70 70),(R Z5410 u112 112),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2185,(R (R Z5837 u39 39) u103 103),Z2185,Z2185⟩,⟨Z2970,(R Z7629 u64 64),Z2970,Z2970⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4593,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1408,(R (R (R Z5561 u39 39) u103 103) u112 112),Z1408,Z1408⟩,⟨(R u49 Z2505 49),(R Z6544 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3100⟩,⟨⟨(R u12 Z517 12),(R Z5233 u79 79),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5678,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨Z2651,(R (R Z6841 u44 44) u68 68),Z2651,Z2651⟩,Z3373⟩,⟨⟨Z982,(R Z5312 u79 79),Z982,Z982⟩,⟨Z1871,(R (R Z5766 u39 39) u103 103),Z1871,Z1871⟩,⟨Z2828,Z7390,Z2828,Z2828⟩,Z3715⟩,⟨⟨(R u88 Z1231 88),Z5442,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2239,(R Z5922 u104 104),Z2239,Z2239⟩,⟨Z2994,(R (R Z7741 u44 44) u104 104),Z2994,Z2994⟩,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4633 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1471 29),(R Z5593 u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2525 49),(R Z6608 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5252 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1730,(R Z5699 u112 112),Z1730,Z1730⟩,⟨(R u49 Z2682 49),(R (R (R Z6900 u64 64) u70 70) u71 71),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3491⟩,⟨⟨(R u88 Z1022 88),(R Z5367 u96 96),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5800,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7539 u44 44) u104 104),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3765⟩,⟨⟨(R u93 Z1287 93),Z5474,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2302 45),(R (R Z6060 u28 28) u70 70),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3021,(R (R Z7814 u64 64) u104 104),Z3021,Z3021⟩,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4716,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1495 93),Z5623,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2558 113),(R Z6700 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3245⟩,⟨⟨Z883,(R (R Z5272 u79 79) u112 112),Z883,Z883⟩,⟨(R Z1786 u39 39),(R (R (R Z5726 u39 39) u96 96) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2756,(R (R Z7033 u64 64) u70 70),Z2756,Z2756⟩,Z3566⟩,⟨⟨(R u93 Z1083 93),Z5387,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2115 109),(R (R Z5820 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2928 113),(R Z7566 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3823⟩,⟨⟨Z1347,Z5493,Z1347,Z1347⟩,⟨(R u45 Z2330 45),Z6216,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3044,(R (R Z4482 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4552 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1388,(R (R Z5537 u96 96) u112 112),Z1388,Z1388⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z6500 u28 28),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,Z3088⟩,⟨⟨(R u12 Z462 12),(R Z5219 u79 79),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1557 29),(R Z5654 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2616 113),(R (R Z6811 u44 44) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3325⟩,⟨⟨Z943,(R Z5296 u79 79),Z943,Z943⟩,⟨Z1831,(R Z5749 u96 96),Z1831,Z1831⟩,⟨Z2785,(R Z7309 u28 28),Z2785,Z2785⟩,Z3641⟩,⟨⟨Z1164,Z5419,Z1164,Z1164⟩,⟨Z2189,(R Z5843 u112 112),Z2189,Z2189⟩,⟨Z2978,(R (R Z7696 u28 28) u64 64),Z2978,Z2978⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4608,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1412,(R Z5567 u112 112),Z1412,Z1412⟩,⟨(R u113 Z2509 113),Z6560,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3105⟩,⟨⟨Z531,(R Z5238 u79 79),Z531,Z531⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R Z5682 u39 39) u103 103) u112 112),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2662,(R (R Z6855 u64 64) u68 68),Z2662,Z2662⟩,Z3390⟩,⟨⟨Z986,(R Z5322 u112 112),Z986,Z986⟩,⟨(R u109 Z1917 109),(R Z5781 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2836 u103 103),Z7496,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3724⟩,⟨⟨(R u88 Z1240 88),Z5448,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2271,(R Z5992 u68 68),Z2271,Z2271⟩,⟨Z2998,(R (R Z7753 u44 44) u64 64),Z2998,Z2998⟩,(R (R (R Z4224 u39 39) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4641 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1475 29),(R Z5602 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2530 49),(R Z6624 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3205⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),(R Z5257 u79 79),(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨Z1737,(R (R Z5712 u96 96) u112 112),Z1737,Z1737⟩,⟨(R u113 Z2714 113),(R (R Z6925 u44 44) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3501⟩,⟨⟨Z1030,Z5373,Z1030,Z1030⟩,⟨Z2041,Z5805,Z2041,Z2041⟩,⟨Z2871,(R Z7543 u104 104),Z2871,Z2871⟩,Z3773⟩,⟨⟨Z1307,Z5479,Z1307,Z1307⟩,⟨(R u109 Z2313 109),(R Z6084 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3028,(R Z7839 u64 64),Z3028,Z3028⟩,Z4348⟩⟩,⟨⟨⟨Z266,(R (R Z5197 u79 79) u96 96),Z266,Z266⟩,⟨(R u29 Z1501 29),(R (R (R Z5627 u39 39) u103 103) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2578 49),(R (R (R Z6730 u64 64) u68 68) u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3261⟩,⟨⟨Z903,(R (R Z5280 u79 79) u112 112),Z903,Z903⟩,⟨Z1799,(R (R (R Z5730 u39 39) u96 96) u103 103),Z1799,Z1799⟩,⟨Z2768,(R Z7090 u71 71),Z2768,Z2768⟩,Z3575⟩,⟨⟨Z1101,(R (R Z5391 u39 39) u103 103),Z1101,Z1101⟩,⟨Z2156,(R (R Z5824 u39 39) u103 103),Z2156,Z2156⟩,⟨Z2947,(R Z7583 u28 28),Z2947,Z2947⟩,Z3842⟩,⟨⟨Z1353,Z5498,Z1353,Z1353⟩,⟨(R u45 Z2335 45),(R Z6251 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3048,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4560 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1394,(R Z5541 u96 96),Z1394,Z1394⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6516 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3092⟩,⟨⟨(R u78 Z492 78),(R (R Z5224 u79 79) u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1567 29),(R (R Z5658 u96 96) u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2642,(R (R Z6830 u28 28) u68 68),Z2642,Z2642⟩,Z3335⟩,⟨⟨Z960,(R Z5301 u79 79),Z960,Z960⟩,⟨Z1847,(R Z5756 u112 112),Z1847,Z1847⟩,⟨Z2792,(R (R Z7345 u28 28) u104 104),Z2792,Z2792⟩,Z3649⟩,⟨⟨(R Z1172 u24 24),(R Z5426 u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2219,Z5852,Z2219,Z2219⟩,⟨Z2985,(R (R (R Z7717 u28 28) u44 44) u64 64),Z2985,Z2985⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4625 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1460 u76 76) u96 96),Z5575,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u113 Z2513 113),(R Z6576 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z5243 u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5687,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2672,(R (R Z6863 u44 44) u68 68),Z2672,Z2672⟩,Z3434⟩,⟨⟨Z993,(R Z5329 u96 96),Z993,Z993⟩,⟨Z1930,(R (R Z5792 u39 39) u103 103),Z1930,Z1930⟩,⟨Z2840,(R (R Z7514 u28 28) u104 104),Z2840,Z2840⟩,Z3756⟩,⟨⟨Z1254,(R Z5455 u96 96),Z1254,Z1254⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6008 u68 68),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3003,(R Z7770 u104 104),Z3003,Z3003⟩,(R Z4248 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4646 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1484 93),(R Z5607 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2550 113),Z6660,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3209⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5261 u79 79) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1753,(R Z5718 u96 96),Z1753,Z1753⟩,⟨Z2734,(R (R Z6970 u64 64) u70 70),Z2734,Z2734⟩,Z3512⟩,⟨⟨(R u29 Z1044 29),(R Z5377 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5811,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u88 Z2879 88),(R (R Z7551 u44 44) u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z3797⟩,⟨⟨(R Z1333 u28 28),(R (R (R Z5483 u39 39) u103 103) u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2318 109),(R (R Z6128 u28 28) u71 71),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3032,(R Z7848 u64 64),Z3032,Z3032⟩,(R Z4401 u112 112)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z5203 u79 79) u112 112),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u29 Z1507 29),(R Z5633 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2588 49),(R (R (R Z6747 u64 64) u68 68) u71 71),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3295⟩,⟨⟨Z908,(R Z5284 u79 79),Z908,Z908⟩,⟨(R Z1812 u103 103),(R Z5735 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2772,(R (R (R Z7127 u28 28) u64 64) u71 71),Z2772,Z2772⟩,Z3613⟩,⟨⟨(R Z1118 u24 24),(R (R Z5396 u39 39) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z2160 u44 44),(R (R (R Z5828 u39 39) u103 103) u112 112),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2953,(R (R Z7611 u64 64) u104 104),Z2953,Z2953⟩,Z3855⟩,⟨⟨Z1357,(R Z5502 u112 112),Z1357,Z1357⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6408 u28 28),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3052,(R (R (R Z4521 u39 39) u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4589 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1401,Z5553,Z1401,Z1401⟩,⟨(R u49 Z2492 49),(R (R Z6529 u28 28) u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3096⟩,⟨⟨(R Z509 u76 76),(R Z5229 u79 79),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1592 93),(R Z5667 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2646,(R (R Z6834 u28 28) u68 68),Z2646,Z2646⟩,Z3353⟩,⟨⟨Z971,(R (R Z5306 u79 79) u112 112),Z971,Z971⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5762 u39 39) u103 103),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R Z2810 u39 39),(R Z7350 u28 28),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3691⟩,⟨⟨(R u88 Z1181 88),(R (R Z5435 u39 39) u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2225,Z5859,Z2225,Z2225⟩,⟨Z2989,(R (R Z7726 u28 28) u64 64),Z2989,Z2989⟩,(R Z4200 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4629 u39 39) u103 103) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5579 u112 112),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u113 Z2521 113),Z6592,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3158⟩,⟨⟨(R u12 Z567 12),(R (R Z5247 u79 79) u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5692,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2678,(R Z6874 u68 68),Z2678,Z2678⟩,Z3460⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R (R Z5355 u39 39) u103 103),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1941,Z5796,Z1941,Z1941⟩,⟨Z2852,(R (R Z7521 u28 28) u64 64),Z2852,Z2852⟩,Z3761⟩,⟨⟨(R u29 Z1266 29),(R (R Z5459 u96 96) u112 112),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2297 45),(R Z6024 u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3008,(R Z7793 u64 64),Z3008,Z3008⟩,(R (R Z4284 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4680,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u93 Z1489 93),Z5618,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2554 113),Z6676,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5265 u79 79) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,(R Z5722 u96 96),Z1761,Z1761⟩,⟨Z2749,(R (R (R Z7015 u64 64) u70 70) u104 104),Z2749,Z2749⟩,Z3559⟩,⟨⟨(R u93 Z1070 93),Z5383,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2083,Z5816,Z2083,Z2083⟩,⟨Z2893,Z7558,Z2893,Z2893⟩,Z3811⟩,⟨⟨Z1343,Z5488,Z1343,Z1343⟩,⟨(R u109 Z2323 109),(R (R Z6168 u64 64) u71 71),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3037,Z4432⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),(R Z5209 u79 79),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1533 93),Z5642,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2602 113),(R Z6797 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z929,(R (R (R Z5288 u39 39) u79 79) u103 103),Z929,Z929⟩,⟨Z1818,(R Z5740 u96 96),Z1818,Z1818⟩,⟨Z2777,(R (R Z7162 u64 64) u71 71),Z2777,Z2777⟩,Z3617⟩,⟨⟨(R u88 Z1125 88),(R Z5403 u112 112),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2178,(R (R Z5832 u39 39) u103 103),Z2178,Z2178⟩,⟨Z2962,Z7618,Z2962,Z2962⟩,Z3861⟩,⟨⟨Z1374,Z5519,Z1374,Z1374⟩,⟨Z2382,(R Z6424 u44 44),Z2382,Z2382⟩,(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z4529 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4544 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1383 u28 28),(R (R (R Z5534 u39 39) u96 96) u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2395 45),Z6444,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3084⟩,⟨⟨(R u65 Z440 65),(R Z5215 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1554 29),Z5648,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2613 113),(R Z6803 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3319⟩,⟨⟨Z934,(R (R Z5293 u79 79) u112 112),Z934,Z934⟩,⟨Z1825,(R (R Z5745 u96 96) u112 112),Z1825,Z1825⟩,⟨Z2782,(R Z7245 u28 28),Z2782,Z2782⟩,Z3633⟩,⟨⟨Z1148,Z5412,Z1148,Z1148⟩,⟨Z2186,Z5840,Z2186,Z2186⟩,⟨Z2973,(R Z7688 u28 28),Z2973,Z2973⟩,Z3874⟩⟩,⟨⟨⟨Z35,Z4596,Z35,Z35⟩,⟨Z1409,(R (R Z5562 u39 39) u103 103),Z1409,Z1409⟩,⟨(R u113 Z2506 113),Z6548,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3101⟩,⟨⟨(R u12 Z518 12),(R Z5234 u79 79),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5679,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2652,(R (R Z6847 u64 64) u68 68),Z2652,Z2652⟩,Z3375⟩,⟨⟨Z983,Z5313,Z983,Z983⟩,⟨(R u45 Z1879 45),(R (R Z5767 u39 39) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2831,(R Z7490 u28 28),Z2831,Z2831⟩,Z3716⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R Z5443 u96 96),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2240,(R (R Z5956 u68 68) u70 70),Z2240,Z2240⟩,⟨Z2995,(R Z7742 u104 104),Z2995,Z2995⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4634 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1472 29),Z5597,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2526 49),(R Z6612 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5253 u79 79) u112 112),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1734,(R Z5700 u112 112),Z1734,Z1734⟩,⟨Z2705,(R Z6903 u70 70),Z2705,Z2705⟩,Z3495⟩,⟨⟨Z1024,(R (R Z5368 u96 96) u112 112),Z1024,Z1024⟩,⟨(R (R Z1974 u70 70) u104 104),Z5801,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7540 u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3767⟩,⟨⟨(R u93 Z1292 93),Z5475,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2304 45),(R Z6064 u70 70),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3023,(R (R Z7822 u44 44) u64 64),Z3023,Z3023⟩,Z4332⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5193 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1497 93),Z5624,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2575,(R Z6712 u64 64),Z2575,Z2575⟩,Z3258⟩,⟨⟨Z894,(R (R (R Z5277 u39 39) u79 79) u103 103),Z894,Z894⟩,⟨(R Z1787 u39 39),(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2757,(R (R Z7061 u44 44) u71 71),Z2757,Z2757⟩,Z3569⟩,⟨⟨(R u93 Z1088 93),Z5388,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2121 109),(R (R Z5821 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),(R (R Z7580 u28 28) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3826⟩,⟨⟨Z1348,(R Z5494 u112 112),Z1348,Z1348⟩,⟨(R u45 Z2331 45),Z6224,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3045,(R (R Z4483 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4553,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1389,(R Z5538 u96 96),Z1389,Z1389⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6504 u28 28) u104 104),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3089⟩,⟨⟨(R u12 Z473 12),(R Z5220 u79 79),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1564 29),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2617 113),(R Z6813 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3327⟩,⟨⟨Z954,(R Z5297 u79 79),Z954,Z954⟩,⟨Z1834,(R Z5750 u96 96),Z1834,Z1834⟩,⟨Z2786,(R Z7312 u104 104),Z2786,Z2786⟩,Z3642⟩,⟨⟨Z1167,(R Z5420 u96 96),Z1167,Z1167⟩,⟨Z2209,(R Z5844 u112 112),Z2209,Z2209⟩,⟨Z2979,(R Z7699 u28 28),Z2979,Z2979⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4616,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1441,Z5570,Z1441,Z1441⟩,⟨(R u113 Z2510 113),Z6564,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z554,(R (R (R Z5239 u39 39) u79 79) u103 103),Z554,Z554⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5683 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2665,(R (R (R Z6856 u44 44) u68 68) u104 104),Z2665,Z2665⟩,Z3403⟩,⟨⟨Z988,Z5323,Z988,Z988⟩,⟨(R Z1920 u103 103),(R (R Z5789 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2837 u103 103),Z7498,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3733⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R Z5449 u112 112),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2276,(R Z5996 u68 68),Z2276,Z2276⟩,⟨Z2999,(R Z7758 u64 64),Z2999,Z2999⟩,(R (R Z4235 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4642 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1476 29),(R (R Z5603 u96 96) u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2531 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3206⟩,⟨⟨(R Z745 u16 16),(R (R Z5258 u79 79) u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1749,(R Z5713 u96 96),Z1749,Z1749⟩,⟨(R u113 Z2719 113),(R (R Z6951 u70 70) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3503⟩,⟨⟨(R u88 Z1033 88),(R (R Z5374 u39 39) u103 103),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2042,Z5806,Z2042,Z2042⟩,⟨(R u88 Z2873 88),(R Z7544 u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z3774⟩,⟨⟨Z1316,Z5480,Z1316,Z1316⟩,⟨(R u109 Z2314 109),(R Z6088 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3029,Z7844,Z3029,Z3029⟩,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z5198 u79 79),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u29 Z1502 29),(R (R Z5628 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2579 49),(R (R Z6734 u68 68) u71 71),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3263⟩,⟨⟨Z904,(R Z5281 u79 79),Z904,Z904⟩,⟨Z1800,(R (R (R Z5731 u39 39) u96 96) u103 103),Z1800,Z1800⟩,⟨Z2769,(R (R Z7094 u64 64) u71 71),Z2769,Z2769⟩,Z3589⟩,⟨⟨Z1114,(R (R (R Z5392 u39 39) u103 103) u112 112),Z1114,Z1114⟩,⟨(R Z2157 u44 44),(R (R Z5825 u39 39) u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2949,(R (R Z7587 u28 28) u64 64),Z2949,Z2949⟩,Z3845⟩,⟨⟨Z1354,(R Z5499 u112 112),Z1354,Z1354⟩,⟨(R u45 Z2337 45),(R Z6252 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3049,(R Z4516 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1395,(R (R Z5543 u39 39) u103 103),Z1395,Z1395⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6520 u28 28),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3093⟩,⟨⟨(R u78 Z502 78),(R Z5226 u79 79),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1568 29),(R Z5660 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2643,(R (R (R Z6831 u28 28) u68 68) u104 104),Z2643,Z2643⟩,Z3339⟩,⟨⟨Z962,(R Z5302 u79 79),Z962,Z962⟩,⟨Z1852,Z5757,Z1852,Z1852⟩,⟨Z2796,(R (R Z7346 u28 28) u44 44),Z2796,Z2796⟩,Z3651⟩,⟨⟨(R u88 Z1175 88),Z5429,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2222,(R Z5853 u112 112),Z2222,Z2222⟩,⟨Z2986,(R Z7718 u28 28),Z2986,Z2986⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4626 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1461 u96 96),Z5576,(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u113 Z2515 113),Z6580,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z5244 u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5688 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2675,(R (R (R Z6868 u44 44) u64 64) u68 68),Z2675,Z2675⟩,Z3436⟩,⟨⟨Z999,(R Z5335 u112 112),Z999,Z999⟩,⟨Z1936,(R (R Z5793 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2841,(R (R Z7515 u28 28) u44 44),Z2841,Z2841⟩,Z3758⟩,⟨⟨(R u29 Z1255 29),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2292 u76 76),(R Z6012 u68 68),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3004,(R Z7776 u44 44),Z3004,Z3004⟩,(R Z4252 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4647 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1485 93),(R (R Z5609 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2551 113),Z6664,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3211⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5262 u79 79) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,(R Z5719 u96 96),Z1755,Z1755⟩,⟨Z2737,(R (R (R Z6985 u28 28) u44 44) u70 70),Z2737,Z2737⟩,Z3528⟩,⟨⟨(R u29 Z1050 29),Z5379,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5813,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u88 Z2881 88),Z7552,(R u88 Z2881 88),(R u88 Z2881 88)⟩,Z3799⟩,⟨⟨Z1335,(R (R Z5484 u39 39) u103 103),Z1335,Z1335⟩,⟨(R u109 Z2319 109),(R Z6132 u71 71),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3033,Z4408⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u14 14),(R Z5206 u79 79),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u29 Z1509 29),Z5635,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2589 49),(R (R Z6768 u28 28) u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3301⟩,⟨⟨Z920,(R (R (R Z5285 u39 39) u79 79) u103 103),Z920,Z920⟩,⟨(R Z1814 u103 103),(R Z5736 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2774,(R (R Z7144 u64 64) u71 71),Z2774,Z2774⟩,Z3614⟩,⟨⟨(R Z1119 u24 24),(R Z5398 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z2162 u44 44),(R (R (R Z5829 u39 39) u103 103) u112 112),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2958,(R Z7612 u44 44),Z2958,Z2958⟩,Z3856⟩,⟨⟨Z1358,(R Z5510 u96 96),Z1358,Z1358⟩,⟨(R u109 Z2363 109),Z6412,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3054,(R (R (R Z4522 u39 39) u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4590 u39 39) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1403,(R Z5554 u112 112),Z1403,Z1403⟩,⟨(R u49 Z2493 49),(R (R Z6532 u28 28) u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3097⟩,⟨⟨Z512,(R (R Z5230 u79 79) u112 112),Z512,Z512⟩,⟨(R u93 Z1594 93),(R (R Z5672 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2647,(R (R Z6836 u28 28) u68 68),Z2647,Z2647⟩,Z3357⟩,⟨⟨Z979,(R Z5307 u79 79),Z979,Z979⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R (R Z5763 u39 39) u103 103) u112 112),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2815,(R (R Z7352 u28 28) u64 64),Z2815,Z2815⟩,Z3708⟩,⟨⟨Z1187,(R Z5438 u112 112),Z1187,Z1187⟩,⟨Z2235,(R Z5864 u112 112),Z2235,Z2235⟩,⟨Z2990,(R (R Z7729 u28 28) u64 64),Z2990,Z2990⟩,(R Z4204 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4630 u39 39) u103 103) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1465 u76 76) u96 96),(R Z5580 u112 112),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨Z2522,Z6596,Z2522,Z2522⟩,Z3176⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z5249 u79 79),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1712,(R Z5693 u112 112),Z1712,Z1712⟩,⟨Z2679,(R Z6876 u68 68),Z2679,Z2679⟩,Z3463⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z5356,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1943,(R Z5797 u112 112),Z1943,Z1943⟩,⟨(R Z2861 u64 64),(R Z7523 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3762⟩,⟨⟨Z1278,(R Z5461 u96 96),Z1278,Z1278⟩,⟨(R u45 Z2298 45),(R (R Z6028 u64 64) u68 68),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3009,(R (R (R Z7802 u44 44) u64 64) u104 104),Z3009,Z3009⟩,Z4298⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4688,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u93 Z1490 93),Z5619,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2555 113),Z6680,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5266 u79 79) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1762,(R Z5723 u96 96),Z1762,Z1762⟩,⟨Z2750,(R (R (R Z7021 u44 44) u64 64) u70 70),Z2750,Z2750⟩,Z3561⟩,⟨⟨(R u93 Z1076 93),Z5384,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2084 45),(R (R Z5817 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),Z7559,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3813⟩,⟨⟨Z1344,(R Z5489 u112 112),Z1344,Z1344⟩,⟨(R u109 Z2325 109),(R Z6192 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3038,(R (R Z4439 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),(R Z5210 u79 79),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5643 u112 112),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2603 113),(R (R Z6798 u68 68) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z930,(R (R (R Z5289 u39 39) u79 79) u103 103),Z930,Z930⟩,⟨Z1819,(R Z5741 u96 96),Z1819,Z1819⟩,⟨Z2778,(R Z7165 u71 71),Z2778,Z2778⟩,Z3618⟩,⟨⟨(R u88 Z1132 88),Z5404,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2182,(R (R Z5833 u39 39) u103 103),Z2182,Z2182⟩,⟨Z2963,(R Z7622 u64 64),Z2963,Z2963⟩,Z3863⟩,⟨⟨Z1376,(R Z5521 u96 96),Z1376,Z1376⟩,⟨(R u45 Z2383 45),Z6428,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3080,(R Z4532 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4546 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1384 u28 28),(R Z5535 u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2398 45),(R Z6448 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3086⟩,⟨⟨(R u65 Z446 65),(R (R Z5217 u79 79) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1555 29),Z5650,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2614 113),(R (R Z6805 u64 64) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3320⟩,⟨⟨Z936,(R Z5294 u79 79),Z936,Z936⟩,⟨Z1828,(R Z5747 u96 96),Z1828,Z1828⟩,⟨Z2783,(R (R Z7247 u28 28) u64 64),Z2783,Z2783⟩,Z3635⟩,⟨⟨Z1160,Z5414,Z1160,Z1160⟩,⟨Z2187,Z5841,Z2187,Z2187⟩,⟨Z2975,(R (R Z7690 u28 28) u44 44),Z2975,Z2975⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4600,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1410,(R (R Z5564 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u113 Z2507 113),Z6552,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3102⟩,⟨⟨(R u12 Z519 12),(R Z5235 u79 79),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5680 u39 39) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2659,(R (R Z6848 u68 68) u104 104),Z2659,Z2659⟩,Z3378⟩,⟨⟨Z984,Z5314,Z984,Z984⟩,⟨(R u109 Z1905 109),(R Z5774 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2834 u103 103),(R Z7493 u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3719⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z5445,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2241,(R Z5980 u68 68),Z2241,Z2241⟩,⟨Z2996,(R (R Z7747 u64 64) u104 104),Z2996,Z2996⟩,(R (R (R Z4222 u39 39) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4635 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1473 29),(R Z5599 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2527 49),(R Z6616 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3195⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z5255 u79 79),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1735,(R Z5701 u112 112),Z1735,Z1735⟩,⟨(R u113 Z2708 113),(R Z6918 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3498⟩,⟨⟨(R u88 Z1026 88),(R Z5369 u96 96),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1975 u70 70),Z5803,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2867,(R Z7541 u104 104),Z2867,Z2867⟩,Z3769⟩,⟨⟨(R u93 Z1293 93),(R Z5476 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2305 45),(R (R Z6072 u70 70) u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3025,(R Z7825 u44 44),Z3025,Z3025⟩,(R (R Z4338 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5194 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5625 u39 39) u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2576 49),(R (R Z6717 u68 68) u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3259⟩,⟨⟨Z900,(R Z5278 u79 79),Z900,Z900⟩,⟨(R Z1788 u39 39),(R (R (R Z5728 u39 39) u96 96) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2762,(R (R Z7084 u28 28) u71 71),Z2762,Z2762⟩,Z3570⟩,⟨⟨Z1091,Z5389,Z1091,Z1091⟩,⟨(R u109 Z2122 109),(R (R Z5822 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,(R (R Z7581 u28 28) u44 44),Z2942,Z2942⟩,Z3829⟩,⟨⟨Z1349,Z5495,Z1349,Z1349⟩,⟨(R u45 Z2332 45),Z6228,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3046,(R (R Z4484 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4556,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1391,(R Z5539 u96 96),Z1391,Z1391⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6508 u28 28) u44 44),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3090⟩,⟨⟨(R u12 Z475 12),(R Z5221 u79 79),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1565 29),(R Z5656 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2628,(R (R Z6817 u64 64) u68 68),Z2628,Z2628⟩,Z3331⟩,⟨⟨Z957,(R (R Z5298 u79 79) u112 112),Z957,Z957⟩,⟨Z1837,(R Z5752 u96 96),Z1837,Z1837⟩,⟨Z2787,(R Z7319 u64 64),Z2787,Z2787⟩,Z3644⟩,⟨⟨(R Z1169 u24 24),(R (R Z5423 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2211 u44 44),(R Z5845 u112 112),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2983,(R (R Z7704 u28 28) u64 64),Z2983,Z2983⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4623 u39 39) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1443,(R Z5572 u112 112),Z1443,Z1443⟩,⟨(R u113 Z2511 113),(R Z6568 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z558,(R Z5240 u79 79),Z558,Z558⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5685 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2669,(R (R Z6857 u68 68) u104 104),Z2669,Z2669⟩,Z3432⟩,⟨⟨Z989,Z5326,Z989,Z989⟩,⟨Z1924,(R (R Z5790 u39 39) u103 103),Z1924,Z1924⟩,⟨(R Z2838 u103 103),(R Z7500 u64 64),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3735⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z5452,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2282,(R (R Z6000 u68 68) u104 104),Z2282,Z2282⟩,⟨Z3000,Z7761,Z3000,Z3000⟩,(R Z4240 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4643 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1477 29),(R Z5605 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2532 49),(R (R Z6649 u44 44) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3207⟩,⟨⟨(R Z747 u16 16),(R (R Z5259 u79 79) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1750,(R Z5715 u96 96),Z1750,Z1750⟩,⟨(R u113 Z2720 113),(R (R Z6958 u64 64) u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3505⟩,⟨⟨(R Z1039 u68 68),Z5375,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z2044,(R Z5807 u112 112),Z2044,Z2044⟩,⟨(R u88 Z2875 88),(R (R Z7545 u64 64) u104 104),(R u88 Z2875 88),(R u88 Z2875 88)⟩,Z3793⟩,⟨⟨(R Z1328 u28 28),(R (R Z5481 u39 39) u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2315 109),(R Z6092 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3030,Z7846,Z3030,Z3030⟩,(R (R Z4390 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),(R (R (R Z5200 u39 39) u79 79) u103 103),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u29 Z1504 29),(R (R Z5630 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2586 49),(R (R (R Z6737 u28 28) u68 68) u71 71),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3291⟩,⟨⟨Z906,(R Z5282 u79 79),Z906,Z906⟩,⟨Z1801,(R (R Z5733 u96 96) u112 112),Z1801,Z1801⟩,⟨Z2770,(R (R Z7106 u64 64) u71 71),Z2770,Z2770⟩,Z3591⟩,⟨⟨(R Z1116 u24 24),(R (R Z5393 u39 39) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z2158 u44 44),(R (R Z5826 u39 39) u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2950,(R Z7589 u104 104),Z2950,Z2950⟩,Z3850⟩,⟨⟨Z1355,(R Z5500 u112 112),Z1355,Z1355⟩,⟨(R u109 Z2360 109),Z6276,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3050,(R Z4518 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4568,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1396,(R Z5546 u112 112),Z1396,Z1396⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6524 u28 28),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3094⟩,⟨⟨(R u78 Z503 78),(R (R (R Z5227 u39 39) u79 79) u103 103),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1569 29),(R Z5661 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2644,(R (R (R Z6832 u28 28) u44 44) u68 68),Z2644,Z2644⟩,Z3351⟩,⟨⟨Z967,(R (R Z5303 u79 79) u112 112),Z967,Z967⟩,⟨Z1858,Z5759,Z1858,Z1858⟩,⟨Z2802,(R Z7347 u28 28),Z2802,Z2802⟩,Z3689⟩,⟨⟨(R u88 Z1178 88),Z5430,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2223,(R Z5856 u112 112),Z2223,Z2223⟩,⟨Z2987,(R (R Z7722 u28 28) u64 64),Z2987,Z2987⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4627 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z5577 u112 112),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u113 Z2516 113),Z6584,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z562 u76 76),(R Z5245 u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5690,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2676,(R Z6869 u68 68),Z2676,Z2676⟩,Z3437⟩,⟨⟨Z1005,(R Z5347 u112 112),Z1005,Z1005⟩,⟨Z1937,(R (R Z5794 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2843,(R Z7516 u28 28),Z2843,Z2843⟩,Z3759⟩,⟨⟨(R u29 Z1260 29),(R Z5457 u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6016 u68 68),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3005,(R Z7786 u64 64),Z3005,Z3005⟩,Z4280⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4648 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1486 93),(R Z5612 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2552 113),Z6668,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3228⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1759,(R (R Z5720 u96 96) u112 112),Z1759,Z1759⟩,⟨Z2743,(R (R (R Z6991 u28 28) u64 64) u70 70),Z2743,Z2743⟩,Z3531⟩,⟨⟨(R u29 Z1051 29),Z5380,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5814,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u88 Z2884 88),(R Z7556 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩,Z3800⟩,⟨⟨Z1336,(R (R Z5486 u39 39) u103 103),Z1336,Z1336⟩,⟨(R u109 Z2320 109),(R Z6148 u71 71),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3034,Z4420⟩⟩,⟨⟨⟨Z314,(R Z5207 u79 79),Z314,Z314⟩,⟨(R u93 Z1531 93),Z5637,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2590 49),(R (R Z6772 u44 44) u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z3311 u112 112)⟩,⟨⟨Z924,(R (R (R Z5286 u39 39) u79 79) u103 103),Z924,Z924⟩,⟨Z1815,(R Z5737 u96 96),Z1815,Z1815⟩,⟨Z2775,(R (R (R Z7151 u64 64) u71 71) u104 104),Z2775,Z2775⟩,Z3615⟩,⟨⟨(R Z1121 u24 24),Z5400,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2176,(R (R (R Z5830 u39 39) u103 103) u112 112),Z2176,Z2176⟩,⟨Z2959,(R Z7615 u44 44),Z2959,Z2959⟩,Z3857⟩,⟨⟨Z1359,(R (R Z5513 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6416,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R (R Z3074 u28 28) u64 64),(R (R (R Z4523 u39 39) u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4591 u39 39) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1404,(R (R Z5559 u39 39) u103 103),Z1404,Z1404⟩,⟨(R u49 Z2500 49),Z6536,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3098⟩,⟨⟨(R u12 Z513 12),(R Z5231 u79 79),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5674,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2649,(R (R (R Z6838 u28 28) u64 64) u68 68),Z2649,Z2649⟩,Z3359⟩,⟨⟨Z980,(R Z5309 u79 79),Z980,Z980⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5764 u39 39) u103 103),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2818,(R (R Z7370 u44 44) u104 104),Z2818,Z2818⟩,Z3710⟩,⟨⟨(R Z1200 u71 71),Z5439,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2236,(R Z5865 u112 112),Z2236,Z2236⟩,⟨Z2991,(R Z7733 u104 104),Z2991,Z2991⟩,(R (R Z4211 u79 79) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4631 u39 39) u103 103) u112 112),Z88,Z88⟩,⟨(R u29 Z1468 29),Z5589,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2523 49),(R Z6600 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R Z5250 u39 39) u79 79) u103 103),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1723,Z5694,Z1723,Z1723⟩,⟨Z2680,(R (R Z6877 u64 64) u68 68),Z2680,Z2680⟩,Z3465⟩,⟨⟨(R u88 Z1016 88),(R Z5358 u112 112),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1971 u104 104),Z5798,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7531 u104 104),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3763⟩,⟨⟨(R u93 Z1281 93),(R Z5468 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2300 45),(R (R Z6032 u70 70) u71 71),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3011,(R (R Z7807 u64 64) u104 104),Z3011,Z3011⟩,Z4300⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4702 u112 112),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u93 Z1492 93),(R Z5620 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2556 113),Z6684,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5267 u79 79) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1763,(R Z5724 u96 96),Z1763,Z1763⟩,⟨Z2752,(R (R Z7026 u64 64) u70 70),Z2752,Z2752⟩,Z3563⟩,⟨⟨(R u93 Z1077 93),(R Z5385 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2095 45),(R (R (R Z5818 u39 39) u103 103) u112 112),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u49 Z2913 49),(R Z7563 u64 64),(R u49 Z2913 49),(R u49 Z2913 49)⟩,Z3818⟩,⟨⟨Z1345,Z5490,Z1345,Z1345⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6204 u104 104),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3042,(R (R Z4440 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z5211 u79 79) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1535 93),(R Z5644 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2604 113),(R (R Z6799 u44 44) u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z931,(R (R (R Z5290 u39 39) u79 79) u103 103),Z931,Z931⟩,⟨Z1821,(R Z5742 u96 96),Z1821,Z1821⟩,⟨Z2779,(R (R Z7169 u64 64) u71 71),Z2779,Z2779⟩,Z3619⟩,⟨⟨(R u88 Z1134 88),(R Z5408 u112 112),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2183,(R (R Z5834 u39 39) u103 103),Z2183,Z2183⟩,⟨Z2964,Z7625,Z2964,Z2964⟩,Z3864⟩,⟨⟨Z1380,(R Z5527 u112 112),Z1380,Z1380⟩,⟨(R u45 Z2385 45),Z6432,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3081,(R (R Z4533 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4548 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1385 u28 28),(R Z5536 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2420 109),(R Z6496 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3087⟩,⟨⟨Z459,(R Z5218 u79 79),Z459,Z459⟩,⟨(R u29 Z1556 29),Z5652,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2615 113),(R (R Z6807 u28 28) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3321⟩,⟨⟨Z941,(R Z5295 u79 79),Z941,Z941⟩,⟨Z1830,(R Z5748 u96 96),Z1830,Z1830⟩,⟨Z2784,Z7285,Z2784,Z2784⟩,Z3639⟩,⟨⟨Z1161,Z5417,Z1161,Z1161⟩,⟨Z2188,Z5842,Z2188,Z2188⟩,⟨Z2976,(R Z7691 u28 28),Z2976,Z2976⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4602 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1411,(R (R Z5565 u39 39) u103 103),Z1411,Z1411⟩,⟨(R u113 Z2508 113),Z6556,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3103⟩,⟨⟨(R u12 Z522 12),(R (R Z5236 u79 79) u96 96),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R Z5681 u39 39) u103 103),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2660,(R (R Z6849 u44 44) u68 68),Z2660,Z2660⟩,Z3385⟩,⟨⟨Z985,(R Z5316 u96 96),Z985,Z985⟩,⟨(R u109 Z1906 109),(R Z5780 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2835,(R Z7494 u44 44),Z2835,Z2835⟩,Z3722⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R (R Z5446 u39 39) u103 103),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2270,(R (R Z5988 u28 28) u68 68),Z2270,Z2270⟩,⟨Z2997,(R Z7748 u44 44),Z2997,Z2997⟩,(R (R (R Z4223 u39 39) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4636 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1474 29),(R (R (R Z5600 u39 39) u96 96) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2528 49),(R Z6620 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3198⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z5256 u79 79),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1736,(R (R (R Z5709 u39 39) u96 96) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2713 113),(R (R Z6921 u28 28) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3500⟩,⟨⟨(R u88 Z1028 88),(R Z5372 u96 96),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5804,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u88 Z2870 88),(R Z7542 u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z3771⟩,⟨⟨Z1304,Z5478,Z1304,Z1304⟩,⟨(R u45 Z2312 45),(R Z6080 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3026,Z7835,Z3026,Z3026⟩,(R (R Z4340 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u71 71) u77 77),(R Z5196 u79 79),(R (R (R Z244 u70 70) u71 71) u77 77),(R (R (R Z244 u70 70) u71 71) u77 77)⟩,⟨Z1500,(R (R Z5626 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u49 Z2577 49),(R (R (R Z6720 u28 28) u68 68) u70 70),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3260⟩,⟨⟨Z901,(R Z5279 u79 79),Z901,Z901⟩,⟨Z1789,(R (R (R Z5729 u39 39) u96 96) u103 103),Z1789,Z1789⟩,⟨Z2763,(R (R Z7087 u71 71) u104 104),Z2763,Z2763⟩,Z3572⟩,⟨⟨Z1095,(R (R Z5390 u39 39) u103 103),Z1095,Z1095⟩,⟨Z2136,(R (R (R Z5823 u39 39) u103 103) u112 112),Z2136,Z2136⟩,⟨Z2946,(R Z7582 u28 28),Z2946,Z2946⟩,Z3830⟩,⟨⟨Z1350,Z5497,Z1350,Z1350⟩,⟨(R u45 Z2334 45),(R Z6232 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3047,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4559 u39 39) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1392,(R Z5540 u96 96),Z1392,Z1392⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6512 u28 28),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3091⟩,⟨⟨(R u78 Z491 78),(R Z5223 u79 79),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1566 29),(R Z5657 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2640,(R (R Z6829 u28 28) u68 68),Z2640,Z2640⟩,Z3333⟩,⟨⟨Z959,(R Z5299 u79 79),Z959,Z959⟩,⟨Z1846,(R (R Z5753 u39 39) u103 103),Z1846,Z1846⟩,⟨Z2791,(R Z7321 u28 28),Z2791,Z2791⟩,Z3645⟩,⟨⟨(R Z1170 u24 24),Z5425,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2212 u44 44),Z5848,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2984,(R (R (R Z7711 u28 28) u64 64) u104 104),Z2984,Z2984⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4624 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1448,Z5573,Z1448,Z1448⟩,⟨(R u113 Z2512 113),(R Z6572 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5242 u79 79) u112 112),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5686 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2671,(R (R (R Z6862 u64 64) u68 68) u104 104),Z2671,Z2671⟩,Z3433⟩,⟨⟨Z992,Z5328,Z992,Z992⟩,⟨Z1928,(R (R (R Z5791 u39 39) u103 103) u112 112),Z1928,Z1928⟩,⟨(R Z2839 u103 103),(R Z7513 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3739⟩,⟨⟨(R (R u88 Z1249 88) u96 96),(R Z5454 u96 96),(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨(R (R Z2290 u76 76) u112 112),(R (R Z6004 u44 44) u68 68),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3002,(R (R Z7769 u44 44) u104 104),Z3002,Z3002⟩,(R Z4244 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4644 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1483 29),(R Z5606 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2549 113),Z6656,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3208⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z5260 u39 39) u79 79) u96 96) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1752,(R (R (R Z5717 u39 39) u96 96) u103 103),Z1752,Z1752⟩,⟨Z2731,(R (R Z6960 u28 28) u70 70),Z2731,Z2731⟩,Z3506⟩,⟨⟨Z1042,Z5376,Z1042,Z1042⟩,⟨Z2047,(R Z5809 u112 112),Z2047,Z2047⟩,⟨Z2877,(R Z7546 u44 44),Z2877,Z2877⟩,Z3794⟩,⟨⟨(R Z1330 u28 28),(R (R Z5482 u39 39) u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2316 109),(R (R Z6100 u64 64) u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3031,(R Z7847 u64 64),Z3031,Z3031⟩,(R (R Z4392 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5201 u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1505 29),(R (R Z5631 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2587 49),(R (R Z6743 u68 68) u71 71),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3292⟩,⟨⟨Z907,(R Z5283 u79 79),Z907,Z907⟩,⟨Z1811,(R Z5734 u96 96),Z1811,Z1811⟩,⟨Z2771,(R (R Z7122 u28 28) u71 71),Z2771,Z2771⟩,Z3595⟩,⟨⟨(R Z1117 u24 24),(R (R Z5395 u39 39) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z2159 u44 44),(R (R Z5827 u39 39) u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2952,(R Z7604 u64 64),Z2952,Z2952⟩,Z3854⟩,⟨⟨Z1356,(R Z5501 u112 112),Z1356,Z1356⟩,⟨(R u109 Z2361 109),(R Z6372 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3051,(R Z4520 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4584,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1400,(R (R Z5551 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u49 Z2490 49),(R Z6528 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3095⟩,⟨⟨(R u78 Z504 78),(R Z5228 u79 79),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1590 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2645,(R (R Z6833 u28 28) u68 68),Z2645,Z2645⟩,Z3352⟩,⟨⟨Z970,(R (R Z5304 u79 79) u112 112),Z970,Z970⟩,⟨(R Z1865 u104 104),Z5760,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2805,(R Z7349 u28 28),Z2805,Z2805⟩,Z3690⟩,⟨⟨(R u88 Z1179 88),Z5434,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2224,Z5858,Z2224,Z2224⟩,⟨Z2988,(R Z7725 u28 28),Z2988,Z2988⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4628 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1463 u76 76),(R Z5578 u112 112),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u113 Z2518 113),Z6588,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z5246 u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5691,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2677,(R (R Z6873 u64 64) u68 68),Z2677,Z2677⟩,Z3439⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R Z5352 u96 96),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1940,(R (R Z5795 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2846,(R Z7517 u28 28),Z2846,Z2846⟩,Z3760⟩,⟨⟨(R u29 Z1261 29),(R Z5458 u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6020 u68 68),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3006,Z7789,Z3006,Z3006⟩,(R (R Z4282 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4668,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u93 Z1488 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2553 113),(R Z6672 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3229⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5264 u79 79) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1760,(R Z5721 u96 96),Z1760,Z1760⟩,⟨Z2748,(R (R Z7008 u64 64) u70 70),Z2748,Z2748⟩,Z3536⟩,⟨⟨(R u29 Z1057 29),(R (R Z5382 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5815,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2887 u104 104),Z7557,(R Z2887 u104 104),(R Z2887 u104 104)⟩,Z3801⟩,⟨⟨Z1341,(R (R Z5487 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u109 Z2322 109),(R Z6156 u71 71),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3035,(R Z4428 u96 96)⟩⟩,⟨⟨⟨Z317,(R Z5208 u79 79),Z317,Z317⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5638 u112 112),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2591 49),(R (R Z6795 u28 28) u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z927,(R (R (R (R Z5287 u39 39) u79 79) u103 103) u112 112),Z927,Z927⟩,⟨(R Z1817 u103 103),(R Z5739 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2776,(R (R (R Z7157 u44 44) u64 64) u71 71),Z2776,Z2776⟩,Z3616⟩,⟨⟨(R u88 Z1122 88),Z5402,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2177,(R (R (R Z5831 u39 39) u103 103) u112 112),Z2177,Z2177⟩,⟨Z2961,(R (R Z7617 u44 44) u64 64),Z2961,Z2961⟩,Z3860⟩,⟨⟨Z1360,(R Z5516 u112 112),Z1360,Z1360⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6420 u104 104),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z4524 u39 39) u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4592 u39 39) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1407,(R (R Z5560 u39 39) u103 103),Z1407,Z1407⟩,⟨(R u49 Z2502 49),(R Z6540 u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3099⟩,⟨⟨(R u12 Z516 12),(R Z5232 u79 79),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5675 u112 112),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨Z2650,(R (R Z6840 u68 68) u104 104),Z2650,Z2650⟩,Z3372⟩,⟨⟨Z981,(R Z5310 u79 79),Z981,Z981⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z5765 u39 39) u103 103),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2822,(R (R Z7382 u44 44) u64 64),Z2822,Z2822⟩,Z3713⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z5441,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2238,(R Z5866 u112 112),Z2238,Z2238⟩,⟨Z2993,(R Z7734 u44 44),Z2993,Z2993⟩,(R (R Z4212 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4632 u39 39) u103 103) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1470 29),(R (R Z5590 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2524 49),(R (R Z6604 u44 44) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z5251 u79 79),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1729,(R Z5698 u112 112),Z1729,Z1729⟩,⟨Z2681,(R (R Z6880 u64 64) u68 68),Z2681,Z2681⟩,Z3489⟩,⟨⟨(R u88 Z1020 88),(R (R (R Z5365 u39 39) u96 96) u103 103),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5799,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7538 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3764⟩,⟨⟨(R u93 Z1286 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2301 45),(R Z6036 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3018,(R Z7810 u104 104),Z3018,Z3018⟩,Z4304⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4712,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1493 93),Z5622,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2557 113),Z6696,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3242⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5269 u39 39) u79 79) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,(R (R (R Z5725 u39 39) u96 96) u103 103),Z1765,Z1765⟩,⟨Z2754,(R Z7029 u70 70),Z2754,Z2754⟩,Z3564⟩,⟨⟨(R u93 Z1082 93),Z5386,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2110 109),(R (R Z5819 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),(R Z7565 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3820⟩,⟨⟨Z1346,Z5492,Z1346,Z1346⟩,⟨Z2329,Z6212,Z2329,Z2329⟩,Z3043,(R Z4472 u96 96)⟩⟩,⟨⟨⟨Z429,(R Z5213 u79 79),Z429,Z429⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5645 u112 112),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2605 113),(R Z6800 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3317⟩,⟨⟨Z932,(R (R (R Z5291 u39 39) u79 79) u103 103),Z932,Z932⟩,⟨Z1822,(R (R Z5743 u96 96) u112 112),Z1822,Z1822⟩,⟨Z2780,(R Z7207 u104 104),Z2780,Z2780⟩,Z3620⟩,⟨⟨(R u88 Z1136 88),(R Z5409 u112 112),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2184,(R (R Z5835 u39 39) u103 103),Z2184,Z2184⟩,⟨Z2965,(R Z7626 u64 64),Z2965,Z2965⟩,Z3866⟩,⟨⟨(R Z1381 u28 28),Z5530,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2386 45),Z6436,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3082,(R (R Z4535 u96 96) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24357 ok24357)
