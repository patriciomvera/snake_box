import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s18163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144024264971190300) (lf 57349) (lf 57349)) (node (lf 3288719405) (lf 1130517865209397262) (lf 3288719405) (lf 3288719405)) (node (lf 122609976533143) (lf 129754720993336) (lf 122609976533143) (lf 122609976533143)) (lf 114852565098911132447113276)) (node (node (lf 13490004101) (lf 819750800967778350) (lf 13490004101) (lf 13490004101)) (node (lf 171531867463732) (lf 1130538758212337712) (lf 171531867463732) (lf 171531867463732)) (lf 1990887) (lf 3457325)) (node (node (lf 963870385950048390) (lf 9150404811357684154414) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325175) (lf 7674638242969750470664) (lf 17114325175) (lf 17114325175)) (lf 1049465172316979368) (lf 3309943)) (node (node (lf 97318121824393) (lf 136353669906516) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772262603) (lf 6789194535126662774806) (lf 15772262603) (lf 15772262603)) (lf 9298276040563618513076) (lf 100066497658934))) (node (node (node (lf 1204363) (lf 94569274638366) (lf 1204363) (lf 1204363)) (node (lf 29140480991253) (lf 738675561106538518) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810643) (lf 134154378182736) (lf 1810643) (lf 1810643)) (lf 8523849825)) (node (node (lf 918828891447050372) (lf 954875282463555660) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515689) (lf 1130533261996294212) (lf 1515689) (lf 1515689)) (lf 6778560549) (lf 3547567)) (node (node (lf 10478164980977407000588) (lf 9298122879135705120814) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115943860034904130) (lf 8707601870102859120652) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 139104127590605) (lf 1597468)) (node (node (lf 8560118009301034123400) (lf 2056219) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130305886822541) (lf 91270471270436) (lf 130305886822541) (lf 130305886822541)) (lf 140204444672231) (lf 14362894422))) (node (node (node (lf 11074084997) (lf 94564442800158) (lf 11074084997) (lf 11074084997)) (node (lf 31339772796951) (lf 11007123492) (lf 31339772796951) (lf 31339772796951)) (lf 8389402717) (lf 3211529)) (node (node (lf 3288457229) (lf 1144050656069271672) (lf 3288457229) (lf 3288457229)) (node (lf 1564843) (lf 16846028880) (lf 1564843) (lf 1564843)) (lf 7986864231) (lf 3457359)) (node (node (lf 99517413531813) (lf 116560447045686) (lf 99517413531813) (lf 99517413531813)) (node (lf 963880284776317062) (lf 7305586271203111387150) (lf 963880284776317062) (lf 963880284776317062)) (lf 1144045712696983726) (lf 11275624544)) (node (node (lf 59926672416781) (lf 698136016963354636) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412365) (lf 6789194543922755797030) (lf 53331750412365) (lf 53331750412365)) (lf 9372058511608756486326) (lf 11274534940))) (node (node (node (lf 4765048839) (lf 6443089950) (lf 4765048839) (lf 4765048839)) (node (lf 100617327796375) (lf 1130534359494672422) (lf 100617327796375) (lf 100617327796375)) (lf 6375989279) (lf 3408159)) (node (node (lf 10182981059645083369476) (lf 117659287601196) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548461) (lf 1130537662458789992) (lf 1548461) (lf 1548461)) (lf 9076870068535266164902) (lf 3195235)) (node (node (lf 100617059377319) (lf 116561923440716) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035271) (lf 114358739402766) (lf 128107132035271) (lf 128107132035271)) (lf 68727329169461) (lf 1144008874291871788)) (node (node (lf 61026184060943) (lf 1130537656284774412) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 101166881374256) (lf 14430134419) (lf 14430134419)) (lf 1121531563521933496) (lf 139649252048924)))) (node (node (node (node (lf 286727) (lf 1135019264605519900) (lf 286727) (lf 286727)) (node (lf 11879686313) (lf 1071941932995690510) (lf 11879686313) (lf 11879686313)) (node (lf 1108007568553951382) (lf 114362363281476) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1139548161054703804)) (node (node (lf 7453250302387237781643) (lf 11678318638) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 136901614297269) (lf 16845832248) (lf 136901614297269) (lf 136901614297269)) (lf 1925315) (lf 3506479)) (node (node (lf 1515671) (lf 109962840309806) (lf 1515671) (lf 1515671)) (node (lf 1548473) (lf 7674737322161552801800) (lf 1548473) (lf 1548473)) (lf 7449976939) (lf 3391869)) (node (node (lf 128104447402121) (lf 1144031961552781398) (lf 128104447402121) (lf 128104447402121)) (node (lf 42336231399437) (lf 96767089967126) (lf 42336231399437) (lf 42336231399437)) (lf 9298276040562678857908) (lf 1116999922186387510))) (node (node (node (lf 1597587) (lf 11274928158) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593337364) (lf 1130511268676403222) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1827027) (lf 3187075)) (node (node (lf 3154370575) (lf 1376334) (lf 3154370575) (lf 3154370575)) (node (lf 516157) (lf 1130538759554515012) (lf 516157) (lf 516157)) (lf 15638241445) (lf 3260741)) (node (node (lf 10551960965571011592206) (lf 138550143057966) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125907840344261) (lf 7674638245168773726220) (lf 125907840344261) (lf 125907840344261)) (lf 1135037413930598604) (lf 95668450738206)) (node (node (lf 11745468587) (lf 1130484879457419272) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132620) (lf 8707655926492527198244) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 136905775440055) (lf 138549404860512))) (node (node (node (lf 13221601413) (lf 95662746484766) (lf 13221601413) (lf 13221601413)) (node (lf 65424767508519) (lf 1130500274633703462) (lf 65424767508519) (lf 65424767508519)) (lf 6241755165) (lf 3408145)) (node (node (lf 5436219407) (lf 95669054717996) (lf 5436219407) (lf 5436219407)) (node (lf 2056371) (lf 1130537660848177232) (lf 2056371) (lf 2056371)) (lf 7986798631) (lf 3539285)) (node (node (lf 125905424130181) (lf 138550679928886) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535120453701) (lf 6493992582353198022670) (lf 44535120453701) (lf 44535120453701)) (lf 1144045712696983726) (lf 136352529449080)) (node (node (lf 130304007577771) (lf 738675560435449868) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750395977) (lf 96768163708966) (lf 53331750395977) (lf 53331750395977)) (lf 66528440393785) (lf 112155286552604))) (node (node (node (lf 13355786375) (lf 14227767326) (lf 13355786375) (lf 13355786375)) (node (lf 135801968320663) (lf 882802294390292528) (lf 135801968320663) (lf 135801968320663)) (lf 843877) (lf 3178789)) (node (node (lf 14295408773) (lf 138550008840236) (lf 14295408773) (lf 14295408773)) (node (lf 16980091053) (lf 1130537662861443182) (lf 16980091053) (lf 16980091053)) (lf 1621361843598311524) (lf 3260777)) (node (node (lf 127004935774343) (lf 136353133035596) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912455598217) (lf 127552879132686) (lf 114912455598217) (lf 114912455598217)) (lf 139104664576213) (lf 95668451147822)) (node (node (lf 97318524510375) (lf 1130485979371716622) (lf 97318524510375) (lf 97318524510375)) (node (lf 12544308438262509879316) (lf 107763951239216) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 136905574121656) (lf 819750793317302300)))) (node (node (node (node (lf 1138821) (lf 14227767324) (lf 1138821) (lf 1138821)) (node (lf 12282405043) (lf 698140415546802196) (lf 12282405043) (lf 12282405043)) (node (lf 778333) (lf 134153572876356) (lf 778333) (lf 778333)) (lf 2089087)) (node (node (lf 5167751181) (lf 963870387090407478) (lf 5167751181) (lf 5167751181)) (node (lf 12416639145) (lf 891820488761327684) (lf 12416639145) (lf 12416639145)) (lf 8929278100447367282850) (lf 3424567)) (node (node (lf 1515657) (lf 963865983540903982) (lf 1515657) (lf 1515657)) (node (lf 565315) (lf 6493893502061884063756) (lf 565315) (lf 565315)) (lf 16040943787) (lf 1597475)) (node (node (lf 101716168319113) (lf 16643981408) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551661581) (lf 101165136543766) (lf 59928551661581) (lf 59928551661581)) (lf 66528440148023) (lf 963880284506996808))) (node (node (node (lf 1409359877) (lf 136350717116446) (lf 1409359877) (lf 1409359877)) (node (lf 134702591025317) (lf 16845553686) (lf 134702591025317) (lf 134702591025317)) (lf 2056403) (lf 3326211)) (node (node (lf 43433863667727) (lf 1144030864859971668) (lf 43433863667727) (lf 43433863667727)) (node (lf 1007679) (lf 16845946950) (lf 1007679) (lf 1007679)) (lf 16443547845) (lf 3211591)) (node (node (lf 319523) (lf 112162266251316) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 7674728317161321299980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1957999) (lf 1335326)) (node (node (lf 15772016811) (lf 1130512367248523272) (lf 15772016811) (lf 15772016811)) (node (lf 61028331806735) (lf 107763145932836) (lf 61028331806735) (lf 61028331806735)) (lf 140204310323415) (lf 16644595832))) (node (node (node (lf 1006706695) (lf 1135002771930857502) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407855638) (lf 891803996086911014) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16980353229) (lf 3277079)) (node (node (lf 5436219401) (lf 100067101294636) (lf 5436219401) (lf 5436219401)) (node (lf 9224227824150015983770) (lf 15838961772) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15638257863) (lf 3440987)) (node (node (lf 8412490009117514285188) (lf 1117002666804510792) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453641) (lf 6789194530728616263694) (lf 44535120453641) (lf 44535120453641)) (lf 16577880275) (lf 810742501865848876)) (node (node (lf 130303739076749) (lf 1130504670935449612) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712332) (lf 107763280150566) (lf 1712332) (lf 1712332)) (lf 8121131113) (lf 245788))) (node (node (node (lf 11208417415) (lf 1144031961552699422) (lf 11208417415) (lf 11208417415)) (node (lf 9076626847213796245654) (lf 936845489918836784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 876579) (lf 3326245)) (node (node (lf 47832447049751) (lf 98967723868206) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 6493884492663606050824) (lf 8523341879) (lf 8523341879)) (lf 1621361843598295112) (lf 3244397)) (node (node (lf 8486285992611741450374) (lf 117654187327566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 936859236700815496) (lf 8707655917696434176020) (lf 936859236700815496) (lf 936859236700815496)) (lf 139104933028021) (lf 1135002774548742190)) (node (node (lf 105015240155279) (lf 792718756098211854) (lf 105015240155279) (lf 105015240155279)) (node (lf 1098999269653364884) (lf 114361021104176) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1007723) (lf 1135002771930857500)))) (node (node (node (node (lf 1138823) (lf 139646433230876) (lf 1138823) (lf 1138823)) (node (lf 16308953267) (lf 882790749048438804) (lf 16308953267) (lf 16308953267)) (node (lf 778315) (lf 127556637229126) (lf 778315) (lf 778315)) (lf 1148555360443547838)) (node (node (lf 94567463469188) (lf 1144014372185554998) (lf 94567463469188) (lf 94567463469188)) (node (lf 1515701) (lf 13154607172) (lf 1515701) (lf 1515701)) (lf 7047258181) (lf 3359035)) (node (node (lf 253979) (lf 7896161322331974303790) (lf 253979) (lf 253979)) (node (lf 1728707) (lf 8707529812508821061644) (lf 1728707) (lf 1728707)) (lf 13429720636300764741676) (lf 95668450738204)) (node (node (lf 128105521160329) (lf 139654620758136) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323589) (lf 8781541974282720559126) (lf 130306155323589) (lf 130306155323589)) (lf 113039213253971785714155574) (lf 13691543628))) (node (node (node (lf 2483200005) (lf 900814488306286622) (lf 2483200005) (lf 2483200005)) (node (lf 9002857885867424759956) (lf 747687708499165220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9224371956932425629850) (lf 3482023)) (node (node (lf 11678113930) (lf 16644374648) (lf 11678113930) (lf 11678113930)) (node (lf 1548459) (lf 1130534361642156102) (lf 1548459) (lf 1548459)) (lf 7449944167) (lf 3342663)) (node (node (lf 1466531) (lf 136351522422836) (lf 1466531) (lf 1466531)) (node (lf 47834058006599) (lf 81373390077966) (lf 47834058006599) (lf 47834058006599)) (lf 13503516619794991923246) (lf 95668787241006)) (node (node (lf 26941055131661) (lf 1130531058946473992) (lf 26941055131661) (lf 26941055131661)) (node (lf 100948774286038799349235726) (lf 129753378816036) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9372063017957968363702) (lf 17047249022))) (node (node (node (lf 2617368583) (lf 112155421147166) (lf 2617368583) (lf 2617368583)) (node (lf 135802102669491) (lf 16845684774) (lf 135802102669491) (lf 135802102669491)) (lf 8523620447) (lf 3473693)) (node (node (lf 12013707411) (lf 112161729380396) (lf 12013707411) (lf 12013707411)) (node (lf 4094009373) (lf 16846323828) (lf 4094009373) (lf 4094009373)) (lf 16040911015) (lf 3408225)) (node (node (lf 10846928735012479320070) (lf 9372062992111659581512) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 101164599672846) (lf 57729259970569) (lf 57729259970569)) (lf 68727597867123) (lf 11544059948)) (node (node (lf 8707709974640019669132) (lf 10403020812) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 130853024677926) (lf 14430150867) (lf 14430150867)) (lf 136905775554793) (lf 11274928156))) (node (node (node (lf 1188989884648439812) (lf 16912449566) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 66524279136309) (lf 1130531061630828592) (lf 66524279136309) (lf 66524279136309)) (lf 1990885) (lf 3309863)) (node (node (lf 14429642899) (lf 819750794927980590) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 78074452492296) (lf 1564855) (lf 1564855)) (lf 136904835899561) (lf 3285391)) (node (node (lf 101716168335525) (lf 16912449614) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044949476249731208) (lf 8707601875600417259542) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104664461525) (lf 1135006073083625524)) (node (node (lf 8781505959783715651750) (lf 1130511268139532302) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426780905495) (lf 135251742343216) (lf 65426780905495) (lf 65426780905495)) (lf 2056427) (lf 963880277192015900))))) (node (node (node (node (node (lf 155653) (lf 954875276826345500) (lf 155653) (lf 155653)) (node (lf 167129056133164) (lf 10403037198) (lf 167129056133164) (lf 167129056133164)) (node (lf 135804116066455) (lf 134152767569976) (lf 135804116066455) (lf 135804116066455)) (lf 139104664527069)) (node (node (lf 13490266249) (lf 900815594260594734) (lf 13490266249) (lf 13490266249)) (node (lf 12416639157) (lf 1130511270958104632) (lf 12416639157) (lf 12416639157)) (lf 1892547) (lf 3359023)) (node (node (lf 1237141) (lf 9297978763947629002798) (lf 1237141) (lf 1237141)) (node (lf 17114325167) (lf 96766150443016) (lf 17114325167) (lf 17114325167)) (lf 1117020816129196200) (lf 3449251)) (node (node (lf 128104984289447) (lf 138552693194836) (lf 128104984289447) (lf 128104984289447)) (node (lf 13758980235) (lf 7231916392896497319958) (lf 13758980235) (lf 13758980235)) (lf 9298276040563618382004) (lf 12215148598))) (node (node (node (lf 1335435) (lf 95668786282526) (lf 1335435) (lf 1335435)) (node (lf 31339638464533) (lf 1130494776001740822) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810635) (lf 135253889826896) (lf 1810635) (lf 1810635)) (lf 8523817057)) (node (node (lf 112161729912964) (lf 13691584588) (lf 112161729912964) (lf 112161729912964)) (node (lf 16711622825) (lf 1071964473856475204) (lf 16711622825) (lf 16711622825)) (lf 15906709733) (lf 3178821)) (node (node (lf 10478164998020038606868) (lf 9371909855430677545006) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926681079912863791333380) (lf 9002749775282748817420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104127590573) (lf 136350381572124)) (node (node (lf 8560118009301034107016) (lf 698134917183275016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306960629901) (lf 8707610890496253411364) (lf 130306960629901) (lf 130306960629901)) (lf 140204444672215) (lf 1335392))) (node (node (node (lf 13221568645) (lf 11543085086) (lf 13221568645) (lf 13221568645)) (node (lf 34638441930775) (lf 1044925283906158628) (lf 34638441930775) (lf 34638441930775)) (lf 6510321693) (lf 3260681)) (node (node (lf 5435940877) (lf 1144052855092527228) (lf 5435940877) (lf 5435940877)) (node (lf 1564827) (lf 1130533262801600592) (lf 1564827) (lf 1564827)) (lf 7449927751) (lf 3539279)) (node (node (lf 95119098552453) (lf 117659958689846) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035937878814244998) (lf 82472901722126) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 131407344877742) (lf 1376419)) (node (node (lf 59926403915789) (lf 698139315498287116) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465229) (lf 7231916401692590342182) (lf 5436465229) (lf 5436465229)) (lf 2039929) (lf 94560953024540))) (node (node (node (lf 9597689991) (lf 639006) (lf 9597689991) (lf 9597689991)) (node (lf 135801968418983) (lf 1130537658029604902) (lf 135801968418983) (lf 135801968418983)) (lf 8523603999) (lf 3440927)) (node (node (lf 12147925139) (lf 11543511084) (lf 12147925139) (lf 12147925139)) (node (lf 2072765) (lf 1130538761970434152) (lf 2072765) (lf 2072765)) (lf 1908841) (lf 3178857)) (node (node (lf 127005338443943) (lf 9298113888429124780108) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912455614601) (lf 8560226076996030562318) (lf 114912455614601) (lf 114912455614601)) (lf 139104933028083) (lf 810743601377476654)) (node (node (lf 61026049777679) (lf 1107970729880502284) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 8707691961886615994416) (lf 1744981) (lf 1744981)) (lf 136905708437688) (lf 783720896249823260)))) (node (node (node (node (lf 548871) (lf 639004) (lf 548871) (lf 548871)) (node (lf 97318457409704) (lf 1130534357884059662) (lf 97318457409704) (lf 97318457409704)) (node (lf 1108003719927611542) (lf 8560226106682844512324) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1139548161054572732)) (node (node (lf 1155085) (lf 1116988376374771758) (lf 1155085) (lf 1155085)) (node (lf 12416639145) (lf 1130531062167699512) (lf 12416639145) (lf 12416639145)) (lf 1925283) (lf 3178801)) (node (node (lf 12416376969) (lf 7896125293534955274286) (lf 12416376969) (lf 12416376969)) (node (lf 1548465) (lf 108860778528776) (lf 1548465) (lf 1548465)) (lf 7315742795) (lf 3416479)) (node (node (lf 101716705222821) (lf 136353804124246) (lf 101716705222821) (lf 101716705222821)) (node (lf 59928820162629) (lf 8707655918795945803798) (lf 59928820162629) (lf 59928820162629)) (lf 2023543) (lf 1135007172595253302))) (node (node (node (lf 7158066364012550996100) (lf 117659019165726) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322573477) (lf 1130512368188047382) (lf 134702322573477) (lf 134702322573477)) (lf 2056415) (lf 3195139)) (node (node (lf 5301854223) (lf 138549740404814) (lf 5301854223) (lf 5301854223)) (node (lf 516147) (lf 936857584546742342) (lf 516147) (lf 516147)) (lf 16443613413) (lf 3293509)) (node (node (lf 10551960982613777399830) (lf 139649654702126) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 112713432342661) (lf 8707655913298387664908) (lf 112713432342661) (lf 112713432342661)) (lf 1135037413930598572) (lf 98966985670686)) (node (node (lf 11611234443) (lf 1130485978969063432) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 9002803831672416895012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905775308983) (lf 139648916504672))) (node (node (node (lf 11074183301) (lf 963865983540641822) (lf 11074183301) (lf 11074183301)) (node (lf 65424767508503) (lf 1130504672680280102) (lf 65424767508503) (lf 65424767508503)) (lf 8389369885) (lf 3457297)) (node (node (lf 3288440841) (lf 9297942734051098345516) (lf 3288440841) (lf 3288440841)) (node (lf 1400987) (lf 1130538760359821392) (lf 1400987) (lf 1400987)) (lf 6912794663) (lf 3359063)) (node (node (lf 125906229502117) (lf 139650191573046) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 90169483231246) (lf 57729259987013) (lf 57729259987013)) (lf 7986913395) (lf 138549740724348)) (node (node (lf 97318390243469) (lf 747682759690207244) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223437) (lf 8707655927592038826022) (lf 6510223437) (lf 6510223437)) (lf 8121147497) (lf 5234737180))) (node (node (node (lf 10134610055) (lf 1144030862041055262) (lf 10134610055) (lf 10134610055)) (node (lf 7010591510958326464662) (lf 1130511270421233712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 876645) (lf 3195173)) (node (node (lf 14295670933) (lf 139649520484396) (lf 14295670933) (lf 14295670933)) (node (lf 1564735) (lf 1130538762373087342) (lf 1564735) (lf 1564735)) (lf 1621353597059760200) (lf 3309929)) (node (node (lf 100617059360903) (lf 138552156323916) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 134149948997646) (lf 128106595131529) (lf 128106595131529)) (lf 139104664576181) (lf 11678277678)) (node (node (lf 105015240155303) (lf 738675560569667598) (lf 105015240155303) (lf 105015240155303)) (node (lf 134704470204565) (lf 9076680886557006659632) (lf 134704470204565) (lf 134704470204565)) (lf 2056315) (lf 954858784151683100)))) (node (node (node (node (lf 1204357) (lf 1135023662652096540) (lf 1204357) (lf 1204357)) (node (lf 12148170899) (lf 747682760227078164) (lf 12148170899) (lf 12148170899)) (node (lf 761931) (lf 135253084520516) (lf 761931) (lf 761931)) (lf 8523800687)) (node (node (lf 42334217805837) (lf 100066833203254) (lf 42334217805837) (lf 42334217805837)) (node (lf 136901614297257) (lf 1130512371275055172) (lf 136901614297257) (lf 136901614297257)) (lf 1876069) (lf 3178809)) (node (node (lf 101165137297544) (lf 95663954706478) (lf 101165137297544) (lf 101165137297544)) (node (lf 581699) (lf 7674485122781442850828) (lf 581699) (lf 581699)) (lf 9224444023324234301610) (lf 10938990620)) (node (node (lf 128105521160357) (lf 16912449632) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827885064449117683724) (lf 108861718052886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 69826975260759) (lf 13423370312))) (node (node (node (lf 2483101701) (lf 139649252048926) (lf 2483101701) (lf 2483101701)) (node (lf 134702322458773) (lf 1130531059885998102) (lf 134702322458773) (lf 134702322458773)) (lf 1728667) (lf 3350935)) (node (node (lf 95667109314694) (lf 14362673238) (lf 95667109314694) (lf 95667109314694)) (node (lf 94905178124558540946620442) (lf 1130531063107223622) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16443547813) (lf 3227975)) (node (node (lf 1351843) (lf 12080234548) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 114358605185036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 69826438094895) (lf 1597470)) (node (node (lf 15771984011) (lf 936833943771676680) (lf 15771984011) (lf 15771984011)) (node (lf 61028197556295) (lf 108862657576996) (lf 61028197556295) (lf 61028197556295)) (lf 140204310323383) (lf 16912769148))) (node (node (node (lf 1543577607) (lf 1144009971319816222) (lf 1543577607) (lf 1543577607)) (node (lf 93696104703966975552176150) (lf 1130512369261789222) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1826911) (lf 3375389)) (node (node (lf 1225023082331226124) (lf 109962706092076) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 4094074925) (lf 16846258284) (lf 4094074925) (lf 4094074925)) (lf 15638257831) (lf 3473755)) (node (node (lf 8412526037914533249156) (lf 138551887888456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259986953) (lf 7674638246268285353998) (lf 57729259986953) (lf 57729259986953)) (lf 16577880243) (lf 819749701120606252)) (node (node (lf 6936768500368374268044) (lf 1130511268005314572) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712328) (lf 108862791794726) (lf 1712328) (lf 1712328)) (lf 8121131065) (lf 138546786844700))) (node (node (node (lf 13356032135) (lf 786462) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651826838) (lf 1130517867491098672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 106994141370981130044981282) (lf 3162407)) (node (node (lf 10256632915856606773254) (lf 9297969756748374245422) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228243487) (lf 7674476113383164837896) (lf 4228243487) (lf 4228243487)) (lf 136904835915977) (lf 3309933)) (node (node (lf 8486322021408760414342) (lf 14362001486) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560226109437932765320) (lf 108861583835156) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136905641205973) (lf 1144009973803499566)) (node (node (lf 131403519221903) (lf 828747553117241358) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098995421161226388) (lf 9076734929752535203888) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2072827) (lf 12080021532)))) (node (node (node (node (lf 1204359) (lf 16643981340) (lf 1204359) (lf 1204359)) (node (lf 8929043885775664726162) (lf 1130512368053829652) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 680011) (lf 127557308317776) (lf 680011) (lf 680011)) (lf 1148555359906676926)) (node (node (lf 112159649513604) (lf 918844286421270600) (lf 112159649513604) (lf 112159649513604)) (node (lf 16711622837) (lf 16845930564) (lf 16711622837) (lf 16711622837)) (lf 7047258149) (lf 3391803)) (node (node (lf 1269907) (lf 116559910174766) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 8707538819708075819020) (lf 1613893) (lf 1613893)) (lf 139104127639757) (lf 98966985670684)) (node (node (lf 6789194545579406164104) (lf 139654889193596) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912724033677) (lf 9076689879462610255894) (lf 114912724033677) (lf 114912724033677)) (lf 140204444672243) (lf 13691805772))) (node (node (node (lf 4630683653) (lf 918828887084204062) (lf 4630683653) (lf 4630683653)) (node (lf 9002839869819446395028) (lf 792723704772952100) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1810525) (lf 3547567)) (node (node (lf 11678113926) (lf 16912810108) (lf 11678113926) (lf 11678113926)) (node (lf 1548443) (lf 1130537660177088582) (lf 1548443) (lf 1548443)) (lf 7986815079) (lf 3391821)) (node (node (lf 1351717) (lf 138550545711156) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 6051207674188580175886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140203773485231) (lf 107214062026798)) (node (node (lf 59926403964965) (lf 1130534357481406472) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465358) (lf 130852890460196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9372063017957968232630) (lf 1135043456478969976))) (node (node (node (lf 4764852231) (lf 13690830878) (lf 4764852231) (lf 4764852231)) (node (lf 101717107859607) (lf 1130531060959739942) (lf 101717107859607) (lf 101717107859607)) (lf 6510338079) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 9150503889449974857772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107757) (lf 16846340214) (lf 8389107757) (lf 8389107757)) (lf 16577781959) (lf 3473761)) (node (node (lf 10847144907794593103878) (lf 13690847308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 8560117990604973473806) (lf 57729796874249) (lf 57729796874249)) (lf 68727329415253) (lf 13087637548)) (node (node (lf 1433647) (lf 16845471756) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 135251071254566) (lf 16309199059) (lf 16309199059)) (lf 136905775554745) (lf 117659019165724))) (node (node (node (lf 11342520455) (lf 17046683678) (lf 11342520455) (lf 11342520455)) (node (lf 171527639580724) (lf 1071953478740197424) (lf 171527639580724) (lf 171527639580724)) (lf 1876163) (lf 3326247)) (node (node (lf 12282159239) (lf 7822239238048180518958) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 6124994647185017716744) (lf 1564847) (lf 1564847)) (lf 136904835670185) (lf 3482023)) (node (node (lf 92919941079177) (lf 17046683726) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 6494001593950499291158) (lf 1663051) (lf 1663051)) (lf 139104664461493) (lf 1144013272338382900)) (node (node (lf 8781505959783715651726) (lf 891797947900542990) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12617996332616565440534) (lf 107764488110136) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2072701) (lf 109957605818396))))) (node (node (node (node (node (lf 286725) (lf 13690830876) (lf 286725) (lf 286725)) (node (lf 11879702701) (lf 16845488142) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568553951430) (lf 7674737355146901635140) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139104664527037)) (node (node (lf 900812293645844612) (lf 95668786544686) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101717107974313) (lf 1130512370469748792) (lf 101717107974313) (lf 101717107974313)) (lf 1892515) (lf 3408175)) (node (node (lf 10134659209) (lf 9371765740242601426990) (lf 10134659209) (lf 10134659209)) (node (lf 1564857) (lf 7674728314962298044424) (lf 1564857) (lf 1564857)) (lf 1117020815994978472) (lf 3187075)) (node (node (lf 101716168335497) (lf 139652204838996) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 7305703369191469744150) (lf 1679437) (lf 1679437)) (lf 9150688575524852891828) (lf 13087719478))) (node (node (node (lf 1597579) (lf 100066832859166) (lf 1597579) (lf 1597579)) (node (lf 64325255864357) (lf 1130500273559961622) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056413) (lf 134156257230956) (lf 2056413) (lf 2056413)) (lf 8389599329)) (node (node (lf 1171471) (lf 1117004869049188428) (lf 1171471) (lf 1171471)) (node (lf 2039993) (lf 1130534361507938372) (lf 2039993) (lf 2039993)) (lf 16443580645) (lf 3195205)) (node (node (lf 10478164998020038606860) (lf 11677728814) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681115941660810297348) (lf 8707610877302113878028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 130307497500845) (lf 11275624478)) (node (node (lf 1400875) (lf 1130480481410842632) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 6789194542823244169252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140204444672183) (lf 1597536))) (node (node (node (lf 10000375941) (lf 1135001672419213342) (lf 10000375941) (lf 10000375941)) (node (lf 65425170178103) (lf 1071946881670430756) (lf 65425170178103) (lf 65425170178103)) (lf 6241820749) (lf 3293449)) (node (node (lf 3288457225) (lf 7822203208151649861676) (lf 3288457225) (lf 3288457225)) (node (lf 2056383) (lf 1071971070926241872) (lf 2056383) (lf 2056383)) (lf 7449927719) (lf 3375445)) (node (node (lf 125905692598437) (lf 12214599734) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575395639430) (lf 8559964868217642598414) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139654017663150) (lf 1597608)) (node (node (lf 90671650296583557193433100) (lf 1130484879725854732) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436465225) (lf 7305703377987562766374) (lf 5436465225) (lf 5436465225)) (lf 8121147509) (lf 95660598870044))) (node (node (node (lf 10134560903) (lf 138546787237918) (lf 10134560903) (lf 10134560903)) (node (lf 105015642742935) (lf 1130538757541249062) (lf 105015642742935) (lf 105015642742935)) (lf 17114587351) (lf 3473695)) (node (node (lf 14295408787) (lf 1144008871808598060) (lf 14295408787) (lf 14295408787)) (node (lf 12685058221) (lf 1130534364192292972) (lf 12685058221) (lf 12685058221)) (lf 66527500738633) (lf 3211625)) (node (node (lf 100616656707719) (lf 117661435084876) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147913) (lf 8707800029585975410702) (lf 128106595147913) (lf 128106595147913)) (lf 136905641320661) (lf 819750800632234030)) (node (node (lf 91276186993368266130636814) (lf 1130538755796418572) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327135043605) (lf 9076626843361478115376) (lf 64327135043605) (lf 64327135043605)) (lf 1121531563521933496) (lf 11543085084)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646433083420) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 1130537656418992142) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 127556503011396) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1139548160517701820)) (node (node (lf 3020136461) (lf 12080971828) (lf 3020136461) (lf 3020136461)) (node (lf 1515703) (lf 1130534360702631992) (lf 1515703) (lf 1515703)) (lf 1990851) (lf 3424565)) (node (node (lf 1220745) (lf 112161863598126) (lf 1220745) (lf 1220745)) (node (lf 1515697) (lf 114358336749576) (lf 1515697) (lf 1515697)) (lf 16040960235) (lf 3383707)) (node (node (lf 97318121808009) (lf 138552827412566) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388872717) (lf 9076590800270807924758) (lf 44535388872717) (lf 44535388872717)) (lf 69827109511255) (lf 1144014371850010678))) (node (node (node (lf 1089541) (lf 11275075614) (lf 1089541) (lf 1089541)) (node (lf 134702322573461) (lf 1130517865746268182) (lf 134702322573461) (lf 134702322573461)) (lf 1826971) (lf 3219847)) (node (node (lf 5301985295) (lf 14228455508) (lf 5301985295) (lf 5301985295)) (node (lf 516139) (lf 1130517868967493702) (lf 516139) (lf 516139)) (lf 15906676933) (lf 3342661)) (node (node (lf 10551960982613777399822) (lf 9372080992216517935150) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111747289221) (lf 9002803818478277361676) (lf 117111747289221) (lf 117111747289221)) (lf 1067481769849749676) (lf 100066497314846)) (node (node (lf 15772000427) (lf 1130494775062216712) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806791) (lf 101166076067876) (lf 61028331806791) (lf 61028331806791)) (lf 140204310421719) (lf 16643981347))) (node (node (node (lf 13221798021) (lf 95663954444318) (lf 13221798021) (lf 13221798021)) (node (lf 30239992635415) (lf 882796796832153638) (lf 30239992635415) (lf 30239992635415)) (lf 14832804045) (lf 3522833)) (node (node (lf 5435924489) (lf 9371729710346070769708) (lf 5435924489) (lf 5435924489)) (node (lf 2056363) (lf 15570526312) (lf 2056363) (lf 2056363)) (lf 16040927463) (lf 3424599)) (node (node (lf 6641602578041397330052) (lf 9372062982216054931510) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 40136939708425) (lf 6494001589552452780046) (lf 40136939708425) (lf 40136939708425)) (lf 16577896691) (lf 139649252352126)) (node (node (lf 130304007577765) (lf 1130494775330652172) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223433) (lf 9076590809066900946982) (lf 6510223433) (lf 6510223433)) (lf 8121147449) (lf 116553869934620))) (node (node (node (lf 11208351879) (lf 14362001438) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651925158) (lf 891809493645049904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 942181) (lf 3227941)) (node (node (lf 954862087049461892) (lf 9372062976718496792620) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228309039) (lf 1130538762775740532) (lf 4228309039) (lf 4228309039)) (lf 13282196222757368004680) (lf 3342697)) (node (node (lf 127005875364007) (lf 139651667968076) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035209) (lf 90169885884436) (lf 128107132035209) (lf 128107132035209)) (lf 139104933028069) (lf 13087653934)) (node (node (lf 97318524477583) (lf 747682759824424974) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269653364932) (lf 7674737344151785357360) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1024123) (lf 963865983540641820)))) (node (node (node (node (lf 1335429) (lf 14362001436) (lf 1335429) (lf 1335429)) (node (lf 16308936883) (lf 1130494775867523092) (lf 16308936883) (lf 16308936883)) (node (lf 1007709) (lf 114362497499206) (lf 1007709) (lf 1007709)) (lf 1148555360443678942)) (node (node (lf 112711552835723) (lf 12215189558) (lf 112711552835723) (lf 112711552835723)) (node (lf 16711622839) (lf 936856485035114564) (lf 16711622839) (lf 16711622839)) (lf 7315726437) (lf 3211577)) (node (node (lf 1269787) (lf 11677581358) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 6051198665889813790732) (lf 1614019) (lf 1614019)) (lf 1941613) (lf 11275624476)) (node (node (lf 128104447385737) (lf 17046683744) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114947084) (lf 8560181045397803286550) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826975031351) (lf 1144024269602144328))) (node (node (node (lf 4630585349) (lf 783720896249823262) (lf 4630585349) (lf 4630585349)) (node (lf 6936804533563976614036) (lf 1130534358420930582) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 2056395) (lf 3416479)) (node (node (lf 9597698182) (lf 1117010366607327318) (lf 9597698182) (lf 9597698182)) (node (lf 1564861) (lf 1130533262130511942) (lf 1564861) (lf 1564861)) (lf 15369543845) (lf 3260743)) (node (node (lf 1368227) (lf 117659824472116) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 134149814779916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13503584176538450182222) (lf 139648916504606)) (node (node (lf 1417261) (lf 10402988040) (lf 1417261) (lf 1417261)) (node (lf 61029271330887) (lf 114360215797796) (lf 61029271330887) (lf 61029271330887)) (lf 140204310192311) (lf 16913031292))) (node (node (node (lf 2617319431) (lf 12080021534) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730988573316399126) (lf 936839992360697894) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6510338135) (lf 3391773)) (node (node (lf 1225023082331226120) (lf 9371846803936382615596) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 4094074909) (lf 16846274670) (lf 4094074909) (lf 4094074909)) (lf 16577847527) (lf 3318163)) (node (node (lf 8412526040113556504708) (lf 139651399532616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 96766553096206) (lf 57729796874309) (lf 57729796874309)) (lf 9224480056519836713138) (lf 954857689941966892)) (node (node (lf 8707709976289488486564) (lf 1130512367516958732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027423944) (lf 114360350015526) (lf 14027423944) (lf 14027423944)) (lf 66528306077753) (lf 139646432690204))) (node (node (node (lf 1122313) (lf 139646433230878) (lf 1122313) (lf 1122313)) (node (lf 9076653868811560468630) (lf 11812429872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892581) (lf 3211559)) (node (node (lf 10256777044238822162438) (lf 7379517380278345973806) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523341871) (lf 6493893499862860808200) (lf 8523341871) (lf 8523341871)) (lf 136904835915945) (lf 3162479)) (node (node (lf 8486322024707295297670) (lf 786510) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044945627757707400) (lf 7305649325995941199894) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 136905641205941) (lf 819754099167117364)) (node (node (lf 131403384938639) (lf 1130504671069667342) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653250196) (lf 127555160834096) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2089211) (lf 12214255644)))) (node (node (node (node (lf 1335431) (lf 16912449564) (lf 1335431) (lf 1335431)) (node (lf 1482805) (lf 16845537300) (lf 1482805) (lf 1482805)) (node (lf 104576584825608356753915930) (lf 129756331606096) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9408965512754617893054)) (node (node (lf 918828891447050372) (lf 109962437705800) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416622761) (lf 1044942876092203076) (lf 12416622761) (lf 12416622761)) (lf 7315693637) (lf 3506491)) (node (node (lf 1269899) (lf 117659421818926) (lf 1269899) (lf 1269899)) (node (lf 46734412161093) (lf 6789140486433576091660) (lf 46734412161093) (lf 46734412161093)) (lf 139104127639725) (lf 100066497314844)) (node (node (lf 8560118009301034123428) (lf 85221681618958) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306155323533) (lf 114359276273686) (lf 130306155323533) (lf 130306155323533)) (lf 136905775538391) (lf 1597518))) (node (node (node (lf 4630814725) (lf 94563234840606) (lf 4630814725) (lf 4630814725)) (node (lf 9002857885867424645268) (lf 882795697320525860) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510321749) (lf 3383707)) (node (node (lf 95667109314694) (lf 17047027838) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056381) (lf 1130538759688732742) (lf 2056381) (lf 2056381)) (lf 7047274567) (lf 3457357)) (node (node (lf 10773348923200854310916) (lf 139650057355316) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821732469624815622) (lf 6493929531958414721038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 140203773452463) (lf 109964250382408)) (node (node (lf 26941055082509) (lf 1130537656016338952) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929432590) (lf 134151425392676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9150697582724241866934) (lf 1144050655733727352))) (node (node (node (lf 2617434119) (lf 1144026463994478622) (lf 2617434119) (lf 2617434119)) (node (lf 135802102669479) (lf 1130533259983028262) (lf 135802102669479) (lf 135802102669479)) (lf 6376054863) (lf 3522845)) (node (node (lf 1220629) (lf 11543363628) (lf 1220629) (lf 1220629)) (node (lf 8389107741) (lf 1130533264412213352) (lf 8389107741) (lf 8389107741)) (lf 16577781927) (lf 3514795)) (node (node (lf 10847144912192639614982) (lf 1144026463994495052) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455614661) (lf 107761669537806) (lf 114912455614661) (lf 114912455614661)) (lf 68727597867093) (lf 1116987276527599660)) (node (node (lf 26941189316623) (lf 1130531059214909452) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916691) (lf 7231952435987167510576) (lf 14295916691) (lf 14295916691)) (lf 136905775456441) (lf 11275075612))) (node (node (node (lf 13490004103) (lf 1144052852273938462) (lf 13490004103) (lf 13490004103)) (node (lf 1405189058262908980) (lf 1130537658700693552) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 1876131) (lf 3375405)) (node (node (lf 14429642887) (lf 7896026214343152943150) (lf 14429642887) (lf 14429642887)) (node (lf 2089151) (lf 7305586267904576503816) (lf 2089151) (lf 2089151)) (lf 1117020816129425608) (lf 3162487)) (node (node (lf 128104447402149) (lf 117661971955796) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302231115) (lf 7305658333195195957270) (lf 5302231115) (lf 5302231115)) (lf 139104664330421) (lf 900827140072210486)) (node (node (lf 8781505959233624260750) (lf 1130512367651176462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672278) (lf 108863999754296) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389566573) (lf 13422362652))))) (node (node (node (node (node (lf 155655) (lf 1117004865827602460) (lf 155655) (lf 155655)) (node (lf 11879702697) (lf 1130531059349127182) (lf 11879702697) (lf 11879702697)) (node (lf 999917328870719638) (lf 108864805060676) (lf 999917328870719638) (lf 999917328870719638)) (lf 1139548161054703836)) (node (node (lf 9597722763) (lf 95668786692142) (lf 9597722763) (lf 9597722763)) (node (lf 12416639157) (lf 12349300792) (lf 12416639157) (lf 12416639157)) (lf 1990891) (lf 3457327)) (node (node (lf 1237129) (lf 7896107279136445759534) (lf 1237129) (lf 1237129)) (node (lf 1564849) (lf 107761266884616) (lf 1564849) (lf 1564849)) (lf 1925227) (lf 3219847)) (node (node (lf 128105521160359) (lf 14362083414) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388921925) (lf 7674638250666331865110) (lf 44535388921925) (lf 44535388921925)) (lf 9298262528114529304756) (lf 1116992774085738550))) (node (node (node (lf 1335443) (lf 112161460944926) (lf 1335443) (lf 1335443)) (node (lf 64325255864341) (lf 1130504671606538262) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810587) (lf 135255768875116) (lf 1810587) (lf 1810587)) (lf 211114689265784)) (node (node (lf 2080497675) (lf 1135019267558703180) (lf 2080497675) (lf 2080497675)) (node (lf 16711622825) (lf 1130537660042870852) (lf 16711622825) (lf 16711622825)) (lf 15638241477) (lf 3227973)) (node (node (lf 10551816850382935736334) (lf 136351119769646) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 117111747322053) (lf 6789194529629104635916) (lf 117111747322053) (lf 117111747322053)) (lf 139104127393965) (lf 94568939094046)) (node (node (lf 3154485291) (lf 698136016694919176) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 96768029491236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905775440087) (lf 136350381572192))) (node (node (node (lf 11074117765) (lf 1144008871808172062) (lf 11074117765) (lf 11074117765)) (node (lf 31339772698647) (lf 792724804284579878) (lf 31339772698647) (lf 31339772698647)) (lf 6241820701) (lf 3326217)) (node (node (lf 5435940873) (lf 7895990184446622285868) (lf 5435940873) (lf 5435940873)) (node (lf 1466539) (lf 1130534362313244752) (lf 1466539) (lf 1466539)) (lf 7986798663) (lf 3424597)) (node (node (lf 99517145063557) (lf 136351656640566) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 8781325797102559870990) (lf 1646665) (lf 1646665)) (lf 139654017630382) (lf 136350717468792)) (node (node (lf 90673421238059478307651596) (lf 1130485979237498892) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223439) (lf 7674638259462424887334) (lf 6510223439) (lf 6510223439)) (lf 66528440393833) (lf 109955994861596))) (node (node (node (lf 11208302727) (lf 139646433083422) (lf 11208302727) (lf 11208302727)) (node (lf 135802505322663) (lf 1130504673351368752) (lf 135802505322663) (lf 135802505322663)) (lf 1585320401457348688) (lf 3490079)) (node (node (lf 12147925125) (lf 136350985551916) (lf 12147925125) (lf 12147925125)) (node (lf 16980091061) (lf 1130537662727225452) (lf 16980091061) (lf 16980091061)) (lf 13282196222757368004680) (lf 3228009)) (node (node (lf 127005875314855) (lf 13690994764) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035269) (lf 9002947934765865107470) (lf 128107132035269) (lf 128107132035269)) (lf 136905641320629) (lf 954858789453594670)) (node (node (lf 91277957943850287122169870) (lf 698139315632504846) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544200348022960848916) (lf 7305793455477668479024) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 136905708339384) (lf 1116987273641295900)))) (node (node (node (node (lf 1106053) (lf 116554675683356) (lf 1106053) (lf 1106053)) (node (lf 3691421747) (lf 1130538755930636302) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 129755526299716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9335178535360133824700)) (node (node (lf 5167620109) (lf 100066833055798) (lf 5167620109) (lf 5167620109)) (node (lf 16711622839) (lf 1130538758749208632) (lf 16711622839) (lf 16711622839)) (lf 1990819) (lf 3359031)) (node (node (lf 12416360585) (lf 9371864819434403758126) (lf 12416360585) (lf 12416360585)) (node (lf 104466222612656) (lf 8560226073697495678984) (lf 104466222612656) (lf 104466222612656)) (lf 15906726059) (lf 3178881)) (node (node (lf 128104984289445) (lf 139652339056726) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162573) (lf 7305739397988488773654) (lf 59928820162573) (lf 59928820162573)) (lf 69827109511223) (lf 1144021519950659638))) (node (node (node (lf 872488965) (lf 1376286) (lf 872488965) (lf 872488965)) (node (lf 101716973625493) (lf 10403102742) (lf 101716973625493) (lf 101716973625493)) (lf 1728715) (lf 3285391)) (node (node (lf 25840603750411) (lf 1117009267095699540) (lf 25840603750411) (lf 25840603750411)) (node (lf 516123) (lf 13288824902) (lf 516123) (lf 516123)) (lf 15906676901) (lf 3162439)) (node (node (lf 303139) (lf 100067638165556) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 8707691942095406694412) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9298226494919463764140) (lf 10939531294)) (node (node (lf 11745452171) (lf 1130511267736879112) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 8707691955289546227748) (lf 44535523106831) (lf 44535523106831)) (lf 140204310421687) (lf 16644333688))) (node (node (node (lf 1105927) (lf 11677319198) (lf 1105927) (lf 1105927)) (node (lf 65424633159703) (lf 1130511269750145062) (lf 65424633159703) (lf 65424633159703)) (lf 16980353237) (lf 3277077)) (node (node (lf 5436219405) (lf 98967589650476) (lf 5436219405) (lf 5436219405)) (node (lf 2056347) (lf 16846225512) (lf 2056347) (lf 2056347)) (lf 16577798375) (lf 3359067)) (node (node (lf 8412526040113757855906) (lf 13422411848) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874311) (lf 91268994875406) (lf 57729796874311) (lf 57729796874311)) (lf 16443662515) (lf 783720904101576748)) (node (node (lf 130304007577741) (lf 828747552983023628) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027423944) (lf 101166210285606) (lf 14027423944) (lf 14027423944)) (lf 66528440295481) (lf 117653515780124))) (node (node (node (lf 13355835527) (lf 1135024762163740702) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925142) (lf 1130512369932877872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 827459) (lf 3309861)) (node (node (lf 1237015) (lf 9372080991117006307372) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 5239505895649074839560) (lf 4228309023) (lf 4228309023)) (lf 1621361843598311496) (lf 3195245)) (node (node (lf 6715398561535624495238) (lf 14227767374) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1044949476249747652) (lf 7674638249566820237332) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 139104933028053) (lf 1116988376039227438)) (node (node (lf 131403519221927) (lf 1130494775464869902) (lf 131403519221927) (lf 131403519221927)) (node (lf 990909030104334484) (lf 108863462883376) (lf 990909030104334484) (lf 990909030104334484)) (lf 1040507) (lf 11677319196)))) (node (node (node (node (lf 1597573) (lf 786460) (lf 1597573) (lf 1597573)) (node (lf 12282388627) (lf 792718756500865044) (lf 12282388627) (lf 12282388627)) (node (lf 778323) (lf 8560226107782356140102) (lf 778323) (lf 778323)) (lf 1148555360443678910)) (node (node (lf 112711552835717) (lf 1116992774421282870) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416622761) (lf 1130517868833275972) (lf 12416622761) (lf 12416622761)) (lf 7852597349) (lf 3277113)) (node (node (lf 237595) (lf 1116988373153202222) (lf 237595) (lf 237595)) (node (lf 1630403) (lf 6493920523659648335884) (lf 1630403) (lf 1630403)) (lf 13429788191944845590604) (lf 94568939094044)) (node (node (lf 128104984289417) (lf 138555109113976) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114897932) (lf 8707754997987748134934) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 113038991888536552793096246) (lf 954875276826345507))) (node (node (node (lf 4630618117) (lf 810742494416699422) (lf 4630618117) (lf 4630618117)) (node (lf 9002857885867424759972) (lf 1130538756467507222) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1663131) (lf 3449251)) (node (node (lf 95667109314694) (lf 1376352) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548467) (lf 1071965573368102982) (lf 1548467) (lf 1548467)) (lf 1892455) (lf 3293511)) (node (node (lf 1400995) (lf 12080382004) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 6493920524759159963662) (lf 1630279) (lf 1630279)) (lf 13503584176538450182190) (lf 94569275613228)) (node (node (lf 26941055131685) (lf 16845438984) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028197523471) (lf 127554355527716) (lf 61028197523471) (lf 61028197523471)) (lf 9372063017957968363734) (lf 17046986878))) (node (node (node (lf 4764803079) (lf 12214255646) (lf 4764803079) (lf 4764803079)) (node (lf 101717107957927) (lf 1130517866820010022) (lf 101717107957927) (lf 101717107957927)) (lf 6510338127) (lf 3440925)) (node (node (lf 1543675923) (lf 7822338316140471222316) (lf 1543675923) (lf 1543675923)) (node (lf 8389107765) (lf 16375513115) (lf 8389107765) (lf 8389107765)) (lf 16040911047) (lf 3375457)) (node (node (lf 1368103) (lf 9298276015816687157320) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 7674674275065304383502) (lf 44535120437257) (lf 44535120437257)) (lf 2007157) (lf 94568939520044)) (node (node (lf 8707709976289488486540) (lf 936833944040112140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 127554489745446) (lf 5839167571) (lf 5839167571)) (lf 8121032761) (lf 109962437656604))) (node (node (node (lf 4899020807) (lf 16643981342) (lf 4899020807) (lf 4899020807)) (node (lf 1515577) (lf 16845766704) (lf 1515577) (lf 1515577)) (lf 1925349) (lf 3260711)) (node (node (lf 12282159251) (lf 7527091332868290822190) (lf 12282159251) (lf 12282159251)) (node (lf 8523341855) (lf 7674485120582419595272) (lf 8523341855) (lf 8523341855)) (lf 136904835899593) (lf 3244399)) (node (node (lf 97318121824421) (lf 16643981390) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044949476249747592) (lf 90170020102166) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 136905641074869) (lf 13087703092)) (node (node (lf 7010555477762724118670) (lf 882790748645785614) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761367) (lf 130853695766576) (lf 1761367) (lf 1761367)) (lf 2056435) (lf 109956397858844)))) (node (node (node (node (lf 1597575) (lf 17046683676) (lf 1597575) (lf 1597575)) (node (lf 31339638579221) (lf 1130538756333289492) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827037) (lf 130855843250256) (lf 1827037) (lf 1827037)) (lf 8523849849)) (node (node (lf 112161729912970) (lf 13423149128) (lf 112161729912970) (lf 112161729912970)) (node (lf 16711622837) (lf 1130531062973005892) (lf 16711622837) (lf 16711622837)) (lf 7852564549) (lf 3350935)) (node (node (lf 10478020865789331144716) (lf 9150548926545760272430) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 46734143692805) (lf 90169349013516) (lf 46734143692805) (lf 46734143692805)) (lf 130307900154029) (lf 1335324)) (node (node (lf 8560118005452542083208) (lf 96767426125872) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306960629957) (lf 127553416003606) (lf 130306960629957) (lf 130306960629957)) (lf 136905775538359) (lf 14362632278))) (node (node (node (lf 9463472261) (lf 954857684640038942) (lf 9463472261) (lf 9463472261)) (node (lf 1499191) (lf 891802896575283236) (lf 1499191) (lf 1499191)) (lf 6510321741) (lf 3178761)) (node (node (lf 1006739465) (lf 1135043456814514296) (lf 1006739465) (lf 1006739465)) (node (lf 1564851) (lf 13959913552) (lf 1564851) (lf 1564851)) (lf 7047274535) (lf 3359055)) (node (node (lf 10773348927598900822020) (lf 12214452278) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 118210990497927) (lf 6789077437138304417806) (lf 118210990497927) (lf 118210990497927)) (lf 139654017663206) (lf 112161461657676)) (node (node (lf 59926672416805) (lf 1130538755527983112) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 135250937036836) (lf 1712209) (lf 1712209)) (lf 9372063017957162926262) (lf 1144052854756982908))) (node (node (node (lf 4764917767) (lf 117653516173342) (lf 4764917767) (lf 4764917767)) (node (lf 135802102669463) (lf 1071947981182058534) (lf 135802102669463) (lf 135802102669463)) (lf 6376054815) (lf 3359007)) (node (node (lf 46732801187861) (lf 116559775957036) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548469) (lf 1130534363923857512) (lf 1548469) (lf 1548469)) (lf 15503777959) (lf 3162467)) (node (node (lf 88859811120685952352403462) (lf 954875277631717452) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 108861181181966) (lf 110514274869385) (lf 110514274869385)) (lf 66528305913909) (lf 1135001675037114412)) (node (node (lf 61026184060967) (lf 1130534357749841932) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309215443) (lf 7674674293757002055728) (lf 16309215443) (lf 16309215443)) (lf 136905708437736) (lf 1376284))) (node (node (node (lf 11342520453) (lf 11544100908) (lf 11342520453) (lf 11342520453)) (node (lf 171531867463734) (lf 1107982275759226928) (lf 171531867463734) (lf 171531867463734)) (lf 1925351) (lf 3391789)) (node (node (lf 14429905047) (lf 100067235512366) (lf 14429905047) (lf 14429905047)) (node (lf 12819292335) (lf 7305658325498614562824) (lf 12819292335) (lf 12819292335)) (lf 1117020816129425576) (lf 3252619)) (node (node (lf 101716705222823) (lf 14227865684) (lf 101716705222823) (lf 101716705222823)) (node (lf 7181295691) (lf 91269531746326) (lf 7181295691) (lf 7181295691)) (lf 9298276040563618513108) (lf 963877534855512118)) (node (node (lf 1450033) (lf 936833944174329870) (lf 1450033) (lf 1450033)) (node (lf 103367511432038389123694614) (lf 114361557975096) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8389500989) (lf 1135017065582231580))))))
set_option maxRecDepth 524288 in
private def p18163 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2532355c05316fd1aa618a8133009a00aa070c0cb01c10e7e256839f06691a3e38286f48cbf014432f46719416282421c465f809e0ca41ae8b5c8cab18f4372464f896a013419846358daa1aaa003c23f000e18d405c86388c7b1c1c335463980ae01445af4635809e002c02a805101722d3a1b0c3610c6713441944537897212640048001105613b404886ed027a0e2631986708113047404441eb83d607a4168437f811e02443f2437b82ee2d6459c853716950d0e18b834086530c5c1a142f1862e0bc2003c08b019a032c003805700a60ca41bf804f05f608fc02a837b009e015c02a8053047e0ca41c4863505c6238c31bc62111d118d619483b88a6f088c62d43ff8c7627c21bfc05700a60ca417d823f00aa013c1bf837b85c206a40e98133061e0a84084837a86ff0ca45f8805306520ffc15e82e31712013c02b805500a608fc1c4837f07a51066010810086ff21fc17d805500ae01d4027837f02c62fbc18b83450802100c30c8c5111ca23b431288ee87ff013c02b805500a608fc194838907730bec18743898542042439b837b970a319c5bd425384a6197a194c205040e21fa070c05717dd001e00380cb019a01dc04680e106520bec1bd87d70ff60a84310830f05c61ffa1bdc05106522d5402780b500420ca43ef8053171208fc02b804f02022fbc20188170c46314440d40e185f6014c02b805101c220043e387fb0232049c22d86630cca18dc31c86cd0d821fdc2fa83b9077a106c298861b0c2e11942c583ff0ff10386028805700a60bec070807500ae0154027805100a608fc19482a10832058c1bd8119024e197c332863d0c721b5c360838916aa0bec11f80b5004200940fa832b08ca0d140808b8488330dfc5e3438980ae0144406881908ae0ee4209846686f701443ea8b5505f6014c02a804f016a00841c48b87178e07d41bd438985420bec029805500ae01d4027837f03ea2e241bdc37b02010dfe0d0836117890dee232832b8bea186a194c2070fbd03863e087dd0fc2046422d81270bea198c33287d90c6e18e436686c107720ef420d85310c2e186c2c5846507fe1f6a003c0cb019a01dc029805500ae01d4027800701c10bc626f8342855304d40ba40e185520bbc17682eb01c220d4411824585c208241fd40e185520bbc175808b06fe023c177837b05e20bac1c480e10bea0ca417081a9188a074c099824507f6209a122c4ad062a0bac28f839914e22fb45c38bc705a2137c084849117be154c1228bf286530bbc1bd82eb107620e44108329064e0cac20c82a1107e040c29b82df061d14de393883702aa037c0d1836716dd038617580e087132f9c5c1831702120e2220ccb8706ba2e121c4cbe717862e0c5ee84df048a0d142018bea85571afc129c70d0dad03a607280e90055001e00382a905de0bb442482ef04a5001e0288057019a001c154838905de0bb417582ab08ae110c1dc86bf0c7a1b5c2334411889a0fba070c37b108e038441943fb85420c3a1c4c2ef05da0bac3e2837f86f61f0407087c28553023415442af862e0d12154c2ef0fa1001e00382ef05da0aa4157437b840a081c41042b1862e137c1a242af9092094e175882904a620f2070c2a101c10aa6046800705de1f2a005c13509be05d2003c2a90196033402b8051000e002c20882ef05da0bac155c2ab054220b2155c84105c20c3c1028209110d094e150820701c30b84187400b902e001e1bf83890832104c17682f105620abc15582a90196033403b805300aa015c028800b000e000423386d70db218f431a868f0d7e195438483bd06f60fec208812318ca180424f83e506461a8c35486290c5e1bd4327853701c21304113825287f7106402880cd00ae104c23386d70c7a1afc1de853100a6106c36583fb05de0bac42e85f50f9d217617782f110f50dee20c8051019a015c20984670dae18f435f83bd0d961a3c1c480cb01160dea415c4b9189d0dee29882a900ae0144635841106f60bbc178805300aa015c415885d06360bb41788c5505de0bc443e4c6b80a6015402b82ef05e220ac3ea46f18dfe1bc262bc54d0afd315662b8c5498d317cc30646a58e0e1a92633c4df02e531960058001093a146419186f10dfe1a9a631c70d0d951f3e30d84650f9d318661f86d898bf18e4360467f8e1619fa437c6370d9920ae20d841905de0bb417582ab0bea185c30d858b08ca0ffc129886f1056212c13b82e318bb081c1874c5b8016002400084a1064604fc62cc6ab0daa19ba62bc4510755315649688c311de081c629c2e118891a3634687030cad314615184fb0bcd185e2fa861690fb21f42938846989f002c000849906463136276864d8d4a1c1c372463b823a02d2208c08d1856034c20884130c9a18ec1dc4c4b89aa14fa282c1a903f1140e28184750a09312624084870a7d311e16381fc8d8704dc09c82d08c7718ec3614c458352075a621c6730e0a1a8a620c6390c96034a61fc70b0ca930f60a082e503a530ee1eb83fc987306a417282d0986f045c22581228a8f1c1433945458a8a11fc2a340b98172006405d46df8c521b7c23946878df61a1a341c70d0d0530d61ec83f098671c2c3844c318e1a197a333c6dd0ccd30be15b826c985b1b8c38286de9857045c04681250c93034c32a870b0c91236e046808f11b530a64b483c112ed) (ReplayFast.packedGroup 6 0x1e2192c3110649209e098815c8b2f04c425f8596903304c44c881e3104d1c0e26a885c8da304d440c440d82621032366c6cd0e061b4240cc25b103120de25f8836967f126425c84ea9677125c2e88800967312542754707889a0fc230dc61b04fd1bfe26685008ddf1c1c377427d849209f426446f78dfe1bda505c1c1093a0e4447246998e1a1a641594837826220da504c4a310f9264626183b706752536243854291df0b9c11a4893848e20e2380c13510310fd62d5827087e70fcc21083f48d170b840e94333862a0cca339c68b0ce5106620c80b28b2f091c0ae446f862a0124449446d88de11b423483f91046092c35b87010b2d23b61db8538899304c426448e58a12146229ac6130a69236e1fb85ba9133120c242802a905b20b435b46418c8201e2449c3a106611b86022809a8c0b134c27f42678b361242131c26304ce0b42239c7070dc211ca0e4c5290a5a18140e447018daa1c02443c4cf09fd05ce09a8172816f021c05b47cb82620154264c4c90f9521f6286852c90df0c4401a832490bb14342a14841899a150a41fcc3f0cc120f60d882d0907304c4265815c906f07740ad48278d6e20b40ad46ed904e19ea323c0790c8e1a7c37684ea905b1b5433c482b892a13b2258c66b0dc510360ef815a8817102c214840c85e301cc17840f58a9a12c4248400380a603d40018078905301143ed4651849e1942413c69f0dda13a2411c4c707f20cf2410c80100ae1bac322c07904e71b54322427184e20afc1394039825e00e2328c1310ca11be6098824902ba1b1c2774651897e01740ae423d8df2194211dc23d056e08ea40cc07318cd2036212841f06021862403c5a50201162609980470299160e2c484790b051a0637d8680900312f427647ff834e079a3fdc4b502a91fe604380988fef15342c047e785fe09aa3eec7dd18351f862eb8b688fbb30842ea8bfe8b7f021c04e45bb8b7612042df4175826a13740ba439785f60e5a348c7030d2109a62dc85b704d2101a12fc25f080d1f6e043809a8fb3047404d47d7810e02d23e7c137035600aa3e5c24902b91f1e00e84908f83132c19dc31306751c26189806106791c1610882d08dfb04d426c84908deb13ac374c15b0d8f151c371468b8e0a1a2a0f8c01b03e11abe0d481f68d571c0c3634551892217dc2a884388d2f133427f4693878e25ca191c311064519ae38286ae8c73109c21b83a6827b04bc09e462f83ee150a316c31109320d54191462b8a8606a416841c983920b4201cc223093600e409f427d84fa186e33987050d25028e2be860a813f027c00880a28c1b0f2c06945998bea11942da86188a6f046417980b102590e5e0d4820503f50e4e1c98413072d10062fa82fd0c350dee1fe886f0cc507b64c8861f1329060e228860c82ff17cc305860d0a9a12ac248416f8266010425982310322054a070c00d0c5a18aa05dc5f50b361864214855480ef0c0c30e4009895205f42804007893604f2000c0cb00a6015402b8051009e038405d8b41170a2df40f6813503062e540038b9909b205c40bf8b8f0bae038402980bb00ae013c02a8b7d01962e140288b4103da060c5ca8135000e2e6426c817102ee2dd424d80010012150c2868b97038604f4335862d0dca01dc278400781c2014c05d8057009e01545be80cb170a01445a081ed03062e54003816f02fe175c5c7416f83062e5409a817109ba172c5cd400781c2014c05d8057009e01545be80cb170a01445a081ed03062e5425c8531026a001c0b8816f09ba2e6c309810111820d1614a85e682030c0430b400781c2014c05d8057009e01545be80cb170a01445a081ed03062e54003807702ee05fc5ba8345171d02ee02a80bb01c21aaa05dc0e100a601445a1810101c20dec027805100a602ec0f681ef168d0dee26f813501c2014c027810106f6060c0b8817f08022e7c2eb8b9088030404027813509be0dec0b8817f02ee060c070800700ee014c0288401168a2cec59f84b90689100602780bb06f704040f680e100a601445a1410181c2032c0298b8881c3040402a805701c22f4a1a2c49b09da1ba4317869704fd038608080e10c71060e09a84d3030605c21a0c4b909dd038602780e103da02ea070c10101c107c601080b482030dec066805517aa0dec02a8051169e1664084837b062e001c02a804f01720d840f881f30202081c1a0834509b62f3c5eb85cf17b50d06200840301fe187444c86231125040602780b5004600840088599017207cc0f8836102120dec18b800700ee015437a86fd068a0d04080847509b60d74136821102a62f645eb8bd10a6e2e8237ec04f06c2042420180ff0bce225a37ac599040e02e2360c21104d916661bd80cb00aa2f221bdc37b09be166234ac63d0d29197e2398c2d09dd0dee32f837b019a0144027800b03da2d8232fc37b019603345f84599862e013c07f834486f7166426f837b0d82197a1bdc4df062e013c1bd83448d97236c40380910fcd0dee2cc86c109be01dc02880ff026a013c1bd81728c3b17d430e437b82fe040c1bd838507a11b060f680b88b3301440658b5509be032c027832906ba16645f446298df21a5a2ccc04f09be0c5c1a280b903ea100c1fb804f06c2001c065807702122fd45fb849909722f845fc85cf09da1b8c31486fd0c26166235fc5e70c26)) (q (ReplayFast.packedGroup 6 0x1ac635880068147113c17380a2829f08c40a74093812604925f5c1610522068218cc319062e101a5f3c137026a07da1f3c23307cd0e5621f839497c315ac2bd84908903120423a858497bf110c587c2d9011a049220dcc0b161e0d3460b43e7896605521c3c41b070e0f9a5eec5a3179f119430c45b58b6a2f3a5edc4a902a92f66181832a97af0b8c6344bcf81fe09ba5e4c46508012f1e2578150978b1a240f34bc38b4a1862344c6670d110e561be8394977f15c4305416b82d61f9a5ddc0eb07e11b2634886628cbb19743644bb783a612bc0a94bb1828208da5d6c3d9080d0eee1be83ba974f13542db4b7d8b2a03c41284b5f89b62d7a0a6c04b02992bfe0b081f68c1b02440548201025a183457ec64b0cc92bee5be8afd00c2017c57d4afd96fa2bfc02e8afc96fb014c02a805716f92e86254804102a12e7e265815a883301ac20c4001800201e2342c68503cd1b7603786dc893f0f9424f40e180da03824a6c48112992e6e24c84ec971f12d45c74b7780962dda2a7c54f0435096e038825b02e52e6602584b30466054a5cbc4b5009a0cd25cac2730dd611a25c8c48708ee1612368c1790da12e3e0268332971319341914b8783c62e0a40cc35d0989191e24c8646883b126420e46a189720eb440c44c580921a8220ec325064611141eb83950d761072206c4c508192dde0c984a916eb08bc0a94b6d89420c8a5a5c3670a012d16075823887030e042894b1f842209ba448c4df02e1208e1a784ea90430d244494819968a0cea386c03b044604fa37bc05d048e209a363c4b302a51af610882ff04dd1ae60758c348d6b03e406d46b389520542358c63d0a731b942754039844600e4283c695050111c60ed815a88db12d40a9446b896a05421c1c1cb02a10ac613b8271048e22420f9c1f3016d03d625f86c681e7132c03081df075a2082070c1f50e19035e5c3838c814f12f437286e30d4a19ac31683c3067500360068b4a80b7158c248400d801a03d40c4806709a605cc11f817103b60e0c1b58bb5021a041c0648b9100b614c4070405b868e016c5d8831317762db45bb89910076035c35886b30d6a1bdc11e86bd01e611c405340f5822203d458f8bb48303084411a40f5801a019c0c082b1066e07fc5da83af026a0e0c1a3836f020e2edc5d680e116ee12f44c886b30cd61bdc371846b0b9e17545df8bbd09ba05c407a81db0a0e14e2235c4bd09ce11ac2368539177e076c26e817086cb06c424842b1801a019c1588bb286bf1b9427340e1974e20645dd40af89aa208a006cb4b001a2e82053c0a701c100361c180af06d60d941a38bb5176600345d840af87062ed41a38111020e2e8405783af175a2e245bb40af820e04441a38059175a2edc5bb835f015d19ee1c5862c86bf091c5c740af97660d7c5d8400d96ea1ae433d86b5047a132c189805902620444083810d175a2ddc5b682470076035c0af80af00192e461b28bb28b2f01742cb489380b2224a363c6c7106d2e3e24c85d702b92dbe24b85d509d90e3601b838c893f127c19244ef8086129c1984383969613bc0338383007e2ed40428181163f03245d344ef82220d0c58f810716962ed45d68b7709de2e841238b6f17652e261238b6e963f2ed41e283cd12e923e648880f111f113c60c48067010913be1d78bb288d313c423484ee868701a41a146f98b9e1be21c1cb4b176a030c58f4089870602225c3c64d16fd1b1e3638b7e970b12f419d483780b220da5c1c4bf02b52dfe24c84ea96df1f04416c82d10712d3e617830e871b0e34316454d8bd215342f3482190421f02476c4970baa13c2449cb75099607744104823989216da410c6b90cf6056a40cc1ef0e1b13640b8470b97660d245d841c989560722134c4dd04d11be625f86f88df70d4c41046f585b230aa374c4bf0de91b5625f86e88da712fc27746cf897e2d3a261c4c310311af626188ec84fb015413e446d80be11b2350c31516dd03d618a80f48d3f0c4c411412f80c2224a003c12f000d028e2f980a28247045c09141278232049a096c119025918062f68600827f04bc09f4125822e049208fc117023d048608b812086430c44190412b823204aa094c1190251057e098815e82b304c40ac433d86260cf20adc13102b51976350865c801b1a7c00646b78daa1ada35dc6fb0d79192e37d864a8c631c2c318469d8e161aea34dc70d0d351076369841c8d371b3c20e42b38d3a0aca318c69b05650036318800c96eb132c03083af0675264602d89909073018441c47fb82661fea3e0c0610f81060e2f981828a6f118429b439f862a0e7a004c4d30011036e08d80da8aab17dc2aa46158bea185230cc5f50c3105c609a817082ab04cc0aa41538266054a0a7c133029d05460998150866b0c5419a45138bf2144a305c5f30c1518262f986088c0f17cc303421b8272086a0a6c1330299183e2f9860e86630c54198432f862a0cba2ccc3010b31002e039800a8c9f0c543274b6f87360cc25b4c2c7058209b25a3c02b090605c20aec4bf02622d1c0ae40af815e03ca5afc06906511b7626b832888df12b4237465b8cb60acc36e869c8cf71a7c33d46e982620d040ef86e88deb04c40ef86f496bb1b1c27546cd89aa143424843fd883a1b341fe4b4f8b9e13245a3c6c709d92d1625884ea96870de41944b41806a) (ReplayFast.packedGroup 6 0x1ce439d802a800f30bc003834715a211bc6278ad1005a2122003c02d000e0ecc6174007800e29d401980d1155501b616582c30c5d00ce61780330fae0d8453a403394ea01bc1b04007800e00bc4ec8ad1005a001c019803500da029c51e406d95a200b4028c11d00a1001e0168ad1185e21240038c2f14ea04541b0806d0fad045616582c303f202e41b04007985e29d456880070946143408a85290a560e740e8818715a20e74266850d0a86076c19d81f506c303441c4433b95a20e741c2805701a229546428b9f18862db20c3c0d1176904565688c2f005a047404d85270131012600f87c6808b2b4408e809b01320e140da81d11476128463b402d94ea003c5578047009200b40038ad105960b0c08a83b509a60d841b983c303f605c40c3841d00ae12b402283ff00f2126c31f866b132101160078aaf008a0cea256c0c513e5126e05e86450cdd107606289fa8787003c3eb8aae86c3001c1da84d3001e2abc56884a30a1a0d821dac3c3001e2abc568800709460ed40078bef018a27b21e1c115001e2abc024800715a2055c02a8c4507862fbc5f9841d0c7e151c206815b09962ada20ec02d00f10f0e0078aaf09460ed628684cd06c30d842868015002e0aec2138c7f0a7d0dce0078aaf00920d1c1b983b5069a0d5c55543b595220d4454a4373873a0f3a1b0c529012e14aa08ac007001e0d840688abe817b1284386400795a230bc003834708de30b45664007800e2b32053c3a10fb1001e0538007185e02f408a8373076a045418b8c6f17ee012420e4373985e001c05380bd022a0c5c1b98c6f009212b21b9cc2f000e029c05e811515a2046c08e84ad0d520f0c5da8ac514e2295424d8372895b18ec20eca6907ff03144fb43c3895a206208acad1190a003c3ec40bd814e001c6178ad1017a003c0378849071229c205ec115000e02f41dacad105960b0c5f68c64817b045424c80bd14e90ece4248ad0817b18ec06289ed017a0dce02a86e8822b001c18b8c2f18de011c1b9807302290dce0398bf706e50e2606289fe86e7280c0628a748677285c06289e6822b01d416582c30c7607ec448800b0522068a05ec437085a109c2198c5a814f029c00780d1018e0ffa053c0a7185e02f4568811d01a2026419d8c59071102f63ec8c2e814f001c18b8c2f00ea2b4408e802d006a00cc0188c6f014e0e8405081d11481029e51e8a19095e27c40e88155045e0682003cc2f06e6029c003802d006a03446438ad0800f2b4408e800701a2026c4248099017a06d40e886ad022a2ed205ec385148a3212028c1d10131001e568800f000e027c1c280510d4a29140688c84800f011c00781b500a218f400380c518550146320811d00ae015402880bc814f029c5364389870a0e741d08a710c5a29a219dcad1036a07440038a3a814f015c568811d19062b4408e80a70136212404c8385074229c40da81d114d218b451d86ad022b0e2400340a7897a267c04581150092011c6058a691476029c04f81b5000e19a4337866b0c6a0cec19e832306fa11741e1841c814f012453484bd15a20e7453880a716fd0dce617807515a219545368a7b00ae0dcc01683b286e729ec08e809b10920e844d38373129d0ece25e899f01162b4408a8049008e302c5348a3b0d4229c41ce809f036a001c334866f0cd618d419d833d076a0ecc20e465595a210dc21684270866031406886550d6219c45628c8110911ac625e8ad1133a32143ec809f005a012402381b5147a126c358499d897a015c0458115006a2cfc24c86e50dc61a94335832306760cf41c283b507661f6420e800f0fae267232acad1156e2aac1ce884918ea027c0168047152206d451f8b3f0caa001a643c7d9190b0e741d08a94990700b401a803314d228ec1d081d101413206007863a98ff05fc21682c30c31291624c8322932327ac4c88a4498fb0d745e3c3990c9d27c602389f094ff01345e34a4789b207bc42e49f1895e07440a848f986de0212424c39d0fb1078e0f183b711f221221d7c42d01de10cc20782c3059607dc53889f114da291c53d8a7f075e078c1fc891098f713542a14bc7839a2f1a63cc03d18ef2db43568389027931d6024839b0fb131ce16582bb023a026c04f804703a931c61a6833a98df046c08e813500e600aa636c437084e047404f809900920e92635c22f07e1319e231812c93af29c4562840d14a926ce21682c30655269e53883ad14d90ebe1d883af156d224603988909347269c4d180bf018626ca4d1c9a3018e275a4d3c9a7138203344ff488184d6091c4404c6589ae2172617c9d9185e29d406589b4985f29d45578063185e27625fcc84b015a217a557c9d914ea030431d8a02868710241a14a9995322b341a58aae808712b4021836917f12106286884097df0b2c1618bee98b718ec3384c558ac61552627ca9906ae2afa624c5630c152fbe0fc8bee87cf012c1f34c4595320d345574c2f8182280a616c359153121f6256887c985718ec4f5487d873221f2000c02f0001305e02b833c8dfb143437e42af88120aba605c499093629a40268a3a97f30e64198456f8ade182a44cc11b023a2262528c47f0a5d02f64fd80bd14a12fde08e80bd83ea02f25fac6f30c6a0c8a5f9cbf303c2077452f4bf3886e10b4213843313da077c3384bef823a02f25f6c63b03ed))) (q (q (ReplayFast.packedGroup 6 0x269a317c12710c225d414182ff149a21cc005899505ee18ba526c95f148707bc40349759326002c3f3c873128a25d43f3423b8952129411d4a4183da264a317c4630fce20fc31748618532218251fc3d9147b0c9c2084a3b89ba16f230ec4650c3928be5f18ba503862c9a50cc0b517cd15d611a823902a1159e257852a82db08442ba856702d920f62fc883c933b0f64226832707d925d63298c31109a25d2430c12707730b7c1dc484d85de11820b9c1fb03ee13640b9466785ce2efa061c0c3133a02fc0638b28824f2184093446b895e08da159c301178508e611a84b30471079e35686670565071e2988bc4824f205c0058925024e0b9c0f380a30c12182c28a845111c60b640468201034e11ac0b8c171038d1a7e0ab826c828f039c0a346838b4a09ba33ec44d07490cae26d85b883cf049c51789250d3e21cc17e81a7040215f416f80a903ce205c33e865305b2023423581c70a2a060a0f3c2f318621a0c09681e708a60caa34fc9250afa002c43a8873102e26543568661187e2132235c2d906f61a7a093ca2f10e6249450c8993024e084423588170a6f16a43298c310a6d049e00589ff102e0b6c2f682f30152069c2d48653024e2512517c00b11c528660058993142f238c43a8873102e16a43298c310d5a26524ffc20111c527ee17e830e90eb0bcc17a88748483090434c49f7883e0fba4f6c431084a0fba4f3c08d162125c62c8833b87ae117c19d46e78de21b9a0b5c0fb02d51b8617d8205061d0e7624184890a7d0c16172857b0a461822090c08f0241002e4b882fb12e20c144b882f905820afc17289e713da22dc0a08c3d0872075411a84ab0282002c370851f073a0e8408681a306e2134c15484fd0ace0122370c6e100320aa408684d3034527ce1ef859d0ace1cea4f6c9e712e20afc45b82e50282066c4f5c10d0469279e1838970886710cc216840693af0d2c58449a7842209aa4b8c29912e1267e083819a92e325c4172830e933b2bd458880cd16a5030e57a8af101862c024c8c4ff0d2e133c30b4971841222da4afc2110b4a09b2195c5310655244e36482549133068c0ce806702e9224e2bb80eb047520362d2880d0c1504ee11a82d1027606940e24861853a22da0a3c14704752136471837b12fd212661f811d12cd208e27d85e89043041c5f540fd81fa0cfc2054819884210bc1d5480f8bf206b41684127823230c434181270d311ab623186ac8ff7018c04247e791c616a440b414b829615d411d47d9988219923e3c5150c0114de31e853712e11e96179812c8c7b02a4179863c82e31a0432c407180e205c23d1c57f04710b2e16382b905960d920d7c47d08f60b1c15c81af047208dc02580e300551cee10a85548e1b08dc11c804b02a11bf63d287a309211b3610a8567017518be4ba862f10e5093629b82f31789049e0f2824d024d19162d98644886f109c21b8c6d07511ace18185f50b6616bc1b2c6c306ca0b42358c0470d651ab6054812c8d4303c4093469f901e04744af467185a21b0c0d684908cdf19bc48980ab109919be05480ad10c1118605584610259195629e84908c8b16bc2484641835a0e0231ec45f025918ee29d83808c5f02ac096460d835a144a1c1c047070516d6078845f02550fce07583f28b53112c587416d892213c40b6826c8ab7156c23944f18b3e16a424844ef8282068a261c2f30c1912b61b684f0882712fc59c438788260e1a250c4bd1045035e1aa80d681eb0d5407a449f88aa30ea24dc4b91055013e24b804e88df015c638446b860216d21cac3c1072910e61728bb0883b129c5a542dd80aa2e1a049c2d9012507d617381f4830f0b740c343ff80c22e7a0a7c4b3029d08b601d849e80bf017c34f4115895e0452053c22d014d0f0e026846a876b06545d0436b86d613ba1d9c04d0ff50ebe17e84010d9a1862049c44901250e260b087e686f7111c587411d889204721b9c57707e10d864ed89d908710cee1bd812a81ab04b457e80d485870bfc57f4267883e10a42bb8bba83eb15c43044187889604920aac527030504760478124823716841334115808e07440aa40d989561bf2053c0d90a9d01b602a8b8280a3135c29f404f8976171c276404596ba056a01fc24702b900361fc8942800f001c00689b4807b0a840cd400d808a2abc3eb8045155e00fc5688051001a0d1c3ec83a1007a047404c81b5070a212408a82c3014d011603e800d985e00fc568842d08660474424809900a211bc0da80451132013c034806700c60194203800d00da2a6426684cf02360ebc517406d823a02640da87d9070a2b44028803d0586061a022cad1007e11bc028884903ea01b40428045062e31bc088819c808b1f64568811d013206d41c28051153200f40228a43153a0b0e2508c7880db00fc3ec8ad1023a026428f81b500a22124027806900ce018c54c806d023600f20facad1007e1f6408e80990a4a14040cc82bb05860c3a01fc00f007e2aba0c3ca91152a293444989f6808b047404d8385013206d4022849918f218ec05340458c76045201eca3b14d200f4022413d80c2130a08dc13d15a2047404c81d1023504f621b842d084e10cc52f8aa3158a2adc41086708237029c08a80330cd2151c20689d7019227b208aca95019227da053cbb5019227aa019c03d094204f2016c11b023a) (ReplayFast.packedGroup 6 0x17dc0998315096a124426a8647149629942e784688c8f2ac40308a890df22b6a079cab115aa12f41a08b3f09d6125407985d7150503ce52c80f300872b4c0218ac08bff126424b8aa680b301640ee80448bbb12641a588008b4712fc27645898bb21fda28cc22f0b11011625f80448a17140c09f84cf0a01141e17e861888c708c423144a7806a12f432344a385ca30e44078542893f091c3ba420380c2077c2068673040510be0e583c2863f072c358424389961c22120c391006e2fd450540d585e602a422d80d4847718844c241bb85be2954187413f8bb213dc25184a709f22a7455588b7085e22b42ec84a3094e2a7427c85dd09ee12a4555889f15460c7c1c284930b16170c31088bd0b4a168c44a88b3037615842fe8bb91802141c09f41bb87ae115422085ed094612a42498c2515ae2ef460185ff0cfa19b4378823b07d21b1434d82410a1606ec28c423b81ba088c11d888c8483318c24f8243048119f61eb80bd027e00cc1f4820f03761b1463186990486127a217c44d07da10bc1e9867c9557228c44f88b707922aac2fe83d518412aae1ea8c1c954730442fe8c0e953b13e42ec84a3152a22ea54ccc6108cd2a561718608952308441438b4492bf0c0c30b43818a360e0249bc2d502451126144895e8243112409042a7854e208a350c2e9126d0a7617786a0828f0a740a3463b836218ea158c0ef056129ee17782f7120920ce22c845b1065224e14f889294eb04d45a3421381c6084a438c45908b6115443847a581521e92538c0c3018a03040648af294db03440678aee94d3137c2484a5f94be2fc23d1c7a314be034457c4a5f8f462d82307c2e70c1d295615f82b5046d29360998a4c94a3110c37a4a4d826e07521f0c515000d084e1f082129007110c21f843d100529061738be10c1d067e0998135033d285e0998a168f87023c3e146b584220c04135421384261ad250cc47514a120262208443087e2022338c2e50ce1204e2208443087a204a50bc1350335008618085af004101a603489ff808202124d3c25302552656048808d0f911fee02087fa8f4703140648b0c847308e43d145bd891a120c2de49938d1a18be41f85b48acb159431742298abe08a24c8c20f0d09095e168825703ed12ae25184ab0bc126260f8887492ff150c2004975896616024b3cb590ba62daa3f0c7e116b101261138049092125165ad8b5709f60f4a008c011001e02d2024c049004a02ca49bc5230ada18220cec19d0336020c27e492585fa0b8c4c884a509461822471c28d061d21d62a9821a84a30bbc12848738aee2d12424c2fb040a068a410c0a901a91ab617a86ac902f0b8c3e3c2f9104115be171856e8aa3136c2a84685834e0b4c318429389ea179a0a1c2930711025e0a180968cff0ba462446558046007450c4601852609b220ac4af0a5108a616a82290d19089e011801d0165002e00588b6823f0a344fd400b8016047c17082090cfd025e04b81d2834b0bf4342400b801622da0d1c2a5061d008610c826c80270084009809a8017002c08f82e107f5002e45b8995102e24940d1811f10e621d43568661187e002c0aa8967023a0b5449b41a39482265432a811f124a0a2c40b82d5034621d443986ad109219820d1c20905c20a8c18782c103461a344bf844d13261a344bf887510e61ab43308c3305aa17bc2258187186e069404580dd082a075c61a85150aae18020d2cc3305aa112c61b81a5044e1f1a20ac87510e61ab43318691128a261c1078b7c834721d43298c3108290556174815480ff050c03f81a290c31b9c28c421f826604d40ce41a5822e0b5c61f8187186e022c10f81a490430a3c187456f889e15ba114c0df04510a2e10482e10515085e10b826e88bf008c00a809888a71144229411f823e117c17188b707f70bec10383fa8fcf0bec103868585460c3a33fc2a113f5047e08f88e28cdf0b8c30544538a4215b4303405b88a2060c305851b0a42016a145c2f905160c3a08fc453023e205a229c9ff1249047e0058937023e24920e2c4d10921047e33f811f05e621ca08fc66f034e047c0e286610a6221cc2008453025919fe4ca81a710ea047c33084158d5a21ca110c2b704dd07160d38685023f023461f811f082a2c3a08fc2d9022e30fc33f8631023e08840e2445f9326117c40b453785f216945a7445f91c61f9c45b845f0602002c14585990a6e24940b08207061e0adc15c83890d920b0c07d8107016a066c0088bda8a6f14dc439445f916e16a422f86528d9320841c4445f942e21cc492828b05fe30c4103830f056e0ae41c482c301de0294094813b08be03fc4c441b7836e1a620a9c4a902a507a60f48b6887eb16ac07f83f51122102a0d2c1d7034a18c22b9c5730aca07ba363c5730bd11a3616a844701be048a2dac2ef0b691a0626785c088db0134236425181e2117c12886c9025508a634682288cab002c49b462f8ae612422bac4310856101a231c0470d8d0b6e0118015013507be29d865480170a6400541278032003c04e400b824e002c17388b703db0bec62e41eb88c60bdc095413b85ee319a005c993024e2184103897505060b7c17f8211001618bc47181ed102e0b6c2fa808d0b521964340813b085a100430c81ef0a76269c08185750472005c00a864482770a0c16f82ff042207fc0f5813b0206)) (q (ReplayFast.packedGroup 6 0x18fe25a85f90be608c40a08ae713c20e8429744bb846225d21f5c33500aa103456a806d03b619ca1d9c22f07650cd60018193159d063e2fb85f50b6e16e41fb823f03e5000e001818f159d08ce15e830e83e720b4121418f831e071615e82c5061d05762fc85f7062e0712001c0030279056e1c2806b808e072c2df400380062a6c0ad8359093201ac13986eb0b462962035c06b14b1056e2eb8a8880d7015404e404d8bf210d4167842b084a2aa454983170aa1000e54484bb027a0134001802f8baa2b62001ca890086138c0d084bb027a0134001802f092a125c01f8ae6805f00bc37d404d84660fac02640038086138c0d080030d8a17cc24a849713c22b9c0e583a11431000e544804309c6068425d813d14b20d4c02b83370d8a12dc00185f50d9e05742d1823f0dc6151c335815b067a1f0405683f700d617a42dd406b89c22794507806b03e508ce52c835300ae1b1425b85f50466170c2e78a1d15b600c403c863f0a8e19ac41c833d047e236a119c23300622872119c35300ae2e5403c404d86a6015c19b84b5009a138c02185f70be60cd45c7857f0b0e0ddc2e1821d04660e6c2ba80790c8618a414045dd892a1bea2bac02f0062271225dc4b5062a010c2718a890bf210d4167842b058a10941648133097626b44d8855104da26fc2e782490d8a135c4dd842b096a04cc18a84250bf210d41678551137e17d435f44bb8976010c27183e7034112ee5448ab10d8a10ac25a8133062a10942fc8435059e154424a84b715b629642e786ed0f9510260ef89088007000c544400d87220c8a001c00d00061022258c5cd04f910260c78ace800700340018a590b9e12ec09e87cb0a8e1b8c18c83e7807e2b4a1a1ca57149e294c63e8a5c807f17e42f9803e84ff17e411ec5f500a106465588a9b15aa135c362413d808626da01fc1cd0acd000e006818f05920b141358043000626dc52c803f09b62b6a04ec359168100fe02a83170bf217dc2fa81330d8a124424984b3013a2b3c01f813d0b8100fe51b8aed0baa00fa09ec0550bee10ac2fa8431081216e42e1803f1461027656783591535000e006818f05920b141358043013a1b140c68afb0bee17d40c88003137226b44df89af048e16e424c85c302b9000e0c88003027906462fb85f5146628dc5158a290d3217042dc83f70b860cf425885dc8007091c001812f0b2e2aca001c5f70bea19dc33c823d04e6000c03c83f7006a1704554413d8bee17d452d8a5314ca293c2dc8499006a170c37d409d94b212dc0218afb001a063c04e84d515c626fc51b8abd06a6165c33c854704e61b8c000807916de27940188aed03960f9c50f409d80862bec006818f05920b1413585f509c2064412389ab146628ac51a8353027a27a42ba85bb04fe1b8c375866b04e62e141d68a2d068628a40268001138e021c0e5839b01390d0e1a984a6832310ac218840703210c6624a84e8832312dc41386770c52064213fc5c3135628cc51a8353068106462fa85bb0b8609fa02ecacf06a626da006c2c9058a09ac02182cd085617cc2fa843102660684254805d032213d426684d103f2103c0068a8f14ca2a0451b8aeb048e077c48089030c3e2412006c2c5059209ac18c800d059a0b140fc85f514de294c55c824903be1942006c2cd058a07e41a18a23049600321a1c5f504920d0c51a865103be2892328c90111fa163448243438492003218cc2cd058a07e4164826b14ce292c5138a85151a093c1fc867c832304cc16482c504d6010c0d084a900ba17e42fb86c509220c5c16482c504d606340c884fb1512296418b842b0862103c51885f5048e1e3c3bf87890b1a2b6a0c8c42b08620c5c20782c9058a09ac2fa877d0f221e542ca8a8f14ca091c51b418d936e2ac41a68a9a80bb17e42fb842b0bea133c2e083190921010e0bd818d032201741a386b1020e0d0c5af82c9058a09ac16685f7085617d42188699080e05642dd85c10b8613540fc8a89008629bc5298a2b1572091c0ef88fe80870d3c52c80430ca201840978a25081a28d2336c5c309d10d0e358805d032205ec1a1869902b219b45584343820e01741a3842b08620d0a33ec1df11f919b61a78a5915122b6c02180610b9e1324328c4950dd90566558834b153503ce2fc85f50e1101760ca817b031a06443288a7901e6151c5458a5b00ba041c519405d8bf217d402e86f7048e103425b81590cda2b7a328c0f30a8e06440c6817b0bf217d437c81070eea12fc518805d0dee19440ad840d151a2a3c0ed867c8eeb05ec52c470989ae152237cca490a8e299c2cb8107144903ce0c68a77032a05ec0c886e301e62b3a362c5f90bee04cc18a84b509211ac60ca8ace8cdb076c2a440f38bf210d4167842b084a04cc079831707fe12d42a88a8909db11a42e78ada87ff17e42fa83ff15062cfc0288a8c87ff0c5c2fc84350bee0b3c215842502660ffc2a88491096e135c2768aa51552173c1a044ed89322cfc27685cf15d5191e5728b3f15410ffe25784b307fe12fc4768a6287ff2ce45b78ae681e717e42fa80f30c8e1a6433981db0d620ffc625866c87ff0ffc5bf8a9287ff17dc2fa806107fe19e435b824307ee2dfc23486f90b862e9c55446b18d322dfc5414699897a12fc529467d89aa1502339c5f50a8919b65298a4f14ca173c2ee46478bf2) (q (ReplayFast.packedGroup 6 0x19425480030bf217dc099813d029313cc0a2c745092104f62548003110e2b6a064c0030bee17cc5cc89ed0afd021e1c8836080cb010c001889e808f07e42044009936e000c020836d02a61fec042806508560cdc00184a90dfe0b3416284310a06142c00481fd053e0f3c2078047029229da02ec4f30921011e0018435084a00fc18f83aa8087011c021834700ba2e3c0c64063800610d421283a713e20e9202ec06300ba000c02580eb02a5018e02e83470006140c02380430006018c236818c80c71094218837280bb018c023804300ba2aca031c047008626dc1a98ab0808f010c0018041008e054c236806302b22aca031c0430006011c236804102a6018c1a58ace80c7056454f404780860d1c0ae8063010e011c3274063808605740438a77027a019c52c8063140a05a4001813d02ba1b1416282cd00c6019c0fb8065059207740648a2d110a0edc56384cd02c605120b4c043027a05740318aad13fa0324537416382c609dc123826b104a02ac447416380860d1c212843102b22a245c7816f18d505761a383d282930b1416482750292288c51a89e903ba0edc442414982ba27bc4fa8149141d05760ae8a4b14ca29841fc824b03c223f20aec1e3151a2bac0a4c3f90561051616282cd03ee281c53c8a5b03ba04445198a5b058a0b244408a8a827b0d1c00189fe810f2a6c55883491581010e1a38003008601a44db4047800610d42128a7f085e0ea2021c0470062010c54f842b062e04cc21285f9086a0b3c25a855115c60a1452d8003068e2e3c327846d010e04f45704087843a08c4043413d843a10c42ab8707045e021e2588a8a808f010c1a3835b008e021c54d85cb08560c5c09984250bf210d416784b501a3154456d409d8b86173c2e38a83022a2a9a043c337000604cc54d83c3096a1b1432781b5050a12dc26b8385010e2b5436284b709d20154327838500060f0c0da86e50dc61bbc2a388e5066e000c04e8ac314fe103204ecc7d15a5021e1a18a610a12218418c404780860c5c19b83470bf210d4167842b084a04cc249849509ca0a142a883431536000c16282c908da2e3c32682310aee09b45448adb0492225a021c04306b20d1c4db800300d1010e5678031826612a40ae40038006010c1a382f100622ac2021c09d0062000c0bb813d02fa2acc0bc8a85010e010c2fb85f301a2011c277814508d21b9437586a504e6131402983e31456161c0818abb07ca286a0a2c5f70be6170c2ea89751575011e04e8031027a000c0bb8a6f0196275402380c50ff227f2068c09d006204f4001817714de032c4ea8047018a27f4043817d156612640bc8a85006a12cc0a28abb0b7e17541c28b8908d10276043813d000605e40bb817d026601cc14284b3028a0524068405380a60272068c0d114f2032c06289dd0fae281a068ca770196031406d80d113a21f5c4fa40db93c21f5c50640d1806a175423486e50d4a29141c289db0b7e2812043c087027a00c4001817702662a4c5358285028a052406580c513a61fe44fc408781a204f4018800302f205dc0be842b059210c409984b50d8a0a140b1816702d213745428ab314de2ab455e85cf080a11a43758273000203144ea89fd073620a4043841901b61aa2068c00302fa010c06884df0d8a0cae1df84df00e62d0a068c13d0062000c0bb80d0863700d433d40d181a229ba142c5f90bee0c5c53441d181a229e20c9c6ef0ab6145a018c043006226da03cc5f90be6159c29481d1070a269401b8a44806300c4001817d159d00c6001835303261b1426e828509da000c0c986c509ba0d4c371866b0dd609cc02b807900620c6c0818a1c863728c402f8ada850b000c0bc8a8883272a6c1a98057094d06462fb85f509ba16da001c00314b1063e2fb85f50655062e1a5822c822b17dc2f984ba800704f419a800307d619d435281930cda0cd41f585470dc606441a980030316064c18d8413019617e42f985ff022a013c4f0834115cd045619a83eb0a8e1b8c0c883531002170c02a80030316064c18d86e9082619e406586b704860fdc2fa818f076616ec26a82850c8e04544ef43b38bf217cc61389e5068307442b3418f8bf217d429f818f15d50c6e1a98a6b0b460d020c9c33503220d4c1f585470dc6000c0c5831b03260d0659d8a7c8327000c19a83eb0cf2151c371819106a60c6c35b824307ee032c209843508561094218834103262b4c08a83608327170c3628337066a000c0c985f5050a050431f85bb092e171c27084a1184e21f45654341866a19dc400431b8bee17cc11889750b861b4a0c8c3eb0a8e1b8c33c8273066a12fc001818b0bee17cc1d986730636194411889750b862b040c8835b0681194625a83150266194433bc49715b10ece1d9867380aa027454d466d8bee17cc11884b30b0e0f8c54d84c589320d6443743b3877e17dc2f983b3092a193411889750b8611a41a38bc715a50ece25f85f70be60ecc118866d12e90ece1d98c7d15610ece1d9834706ba104c55a43b3896a0b3415e842508622e3c26283f103ae0eca328c65106b613aa328c5f9086a0b3c2158425155a2b242a88acb0b8e13a2206ca73106e10345638aad0dba2802326c495092e2b9c5648c7d1575168e01a8325893217dc2f982310966161c4ba83e30b860c9432685a287d7000c0c583eb14ed) (ReplayFast.packedGroup 6 0x10c1f28a1d021e2a242ea849b0dca1a940c980050cf500de5678041006a14c41df806300060b142fa8133050a054401b81cb14d614141c5896d121a14cc4ad40378082000c0a881b5092a00d40048043026600dc02689d3013a0e3c24d86e711c900de020800302a206d42158317026610942fc8435059e154425c8495006a010c1c588e50de61bbc31a86e5071a20ac09e89e4806b00fc0188acf006a2b0401b803f00a209fc4dd4037806e01d4271804300060dd444f404580aa011201bc03504fe2b5201ac04714ee2b04023804f00e601a425c8037136e014c3528065006e1254004804302662a2427586e30a8e00d455384b3050a01343e58a4e806b010c01a8a4515b212cc0434065958200dc023804f00062a242ab84e30be617542fe85e9117d014e25c8495008614e2027c07300d212e401b84950086000c03286e50dc61a942a38a7700a6013c03689af137a003411689a500f226a2036c0530d4a00dc24a8043000601b416e8a4f14c6003411689cd142a01e60e5851880db00dc29886a501b6014c24a80430006031405b807900d902de52789ef001a01bc05b89cc81b7125402182cd058a076c0fe806d149e003401a89cd02b62912062c49514c603140ed806c80a7000c2fb85f300a503165538a0d001a01bc05b89e080f317cc2fa85fd118614cc4554065806e125402184e70b86045401b804300ca1744576841302a6298a032c5c3022a138c032407380d200dc0048a9314de26c401a84b9092a010c5bf86e50d4a003452289d5070a072c04f406980122ac4028c00300d1011e5608003007e01a40238a9a809f000c215843109be1c0403986d104ba0aba023cac1007e00dc02389b70086125412081ff0a2a000c59f86e50d4a013c23180c500a2283403780da80a3010c01a8a45070a08b450e88291409013e0218003059a0af40eb814f13c208b44e2822f0299011e0ff81c4807f002455840378012013c5498ab5000627c44ea8037008e2acc01f8ab900862cfc37286a5148a0e14064403f800627c44ea8037008e2acc01f8a6f008603241c28a450d4a1b9406089fd01c21a645bf4047807e29bc00189f113aa12bc02380cb1361011e537804300060b34162804106da12b437f8a53008e2ae2027c0030062013c56e89f1007e277453c80cb00d226e2027c5f90bea01441f3804e80d30d8c034404f809e00240218003059a0b140998aa1154a29ac2578285009a293c0fc809d03be1b54441805506c626ba027c3170086000c2fc8435059e10ac212813300f2191c59f89f1095e277c1428551006e29841ff8aeb064a013c57440798dca1a9424c80430006227c1b18ad3095e032403c8385006a0c8a0a2c5f9059a0b142fa853f0a8a13640fb410b8b86296c2e885d714c6045452540af80821f6a02fc38b12b501762fc85f3095e073429740098086000c44f805f015e002402180030bf217dc09984a90216017455484cf0289042e54b85f90bee1cf424884cd154a0eb444e405d8952000c2fc85f7026601740018043015e12a42fa85c3117a18142c7858d03e6293a02ec74500ba22e2057c00900c6000c08580af02b30e2c451413195a627c41b0410b8012018c56980c98bf217cc20a40af80122b02006c0370019017e004833706dd015e25980c880a712cc5cc823113da161a004c0090086015c057810b02622a6c5448adb1342125c25e8557066e17dc2f5842b0bea10c45b786e50dc61bac35285470cd609cc0c58053143a26dc02f8a590bd209a202fc59700bd042e0048acf021602bc0ac86e50d4a057a029c4bd006a21bc0298c1708de0c8c1eb845d06fa11141fe415f8086000c15e82c515362b642598b99143a00ec191830f010f000c21a842b084a10c401f808682b312f40218ad9096603242e184e682a717dc2fa84dd04ba16e2057c05700120cdc02180030bee10ac21285f508622b3c54d8adb097a054c1f68ad902b202bc50e804b08ea16dc12f85b8815f0cdc2fb84310bea10ac1348a5900c208b41f286a30a8e19ac3e0824307ee02bc2dd8ad5047e057c299898482b3054c56c8a9b159e126402185c302b22874626822c82b3010c00185f3009612bc56985fd12a6043c1ba41538bb604520a4c10f1439021e5698383010d017e0828a3080af0024567805715aa172c26380430bf217d42a2853f03b6136402f86e302922e6c52741498b96010c369405f80be042e24c8a9a80bf010c335805f0a8e296403086cf00da26dc518810b1511015e19b800900ae11d40a481308097012c5ba41498b16010c2fa813d0c2625544cc83750bbe05bc2f3413d8b86171c0648ad88263002456740658b9617145704057898e162c00483370626010c001842b08622b3c54d84050932015c25784b315a62b64284854b0b8e139c37286e308e619ac09887ad00be29642f2825b1461015e24c8043000617e421a85f7085610942f985f5086204cc248805715a627c42948361070a00dc19187b90f421a942c6835e80af142438887b90f4216342c9865e8013019400484a9066e010c00185f90bee10ac16284250bea0b242188133027a162c202814901920fb454d8ad900ae28745bb8a890b92230445a87490b2a124444b84d304d9015e26380570bea0f9411686a30cd60cf4458858d115d052625480030bf217dc0998148827b))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce05b807281af0bf430b40b18c461ee2019c033013a0c5418b80b106e1030616680c081a30e1c34d40cf8ae206ea066c45708cd0326390879d0e661d6c0558a50818b1ed431287b08183000c0ea40bd85c60c3a05bc31500660c5c05b8371013a02c205bc00b077e0e7404e82fd07a21ec43ce86250f6a0b8c0aa87330eb602ac3908a5103fe0c3c15087448073081401c40b1890611ec18b831506de020c27f406785be019a057ca990d19027601980370e89021e1a98b0480ab0a5402a40858d761b6a03cc99f04d501ce17e84010c2e11942de406d85c6047a035c25308cd01a6180828f0b4a08843e3406785360c3a032c2f31041018e34680618cba0fa202fc1a70162093202ec12b107e1a3202cc2fd17b9015e228866680ab0844180868280a7083c13c859104a1014617c826a809f15dc1f9404d86021122025c3e51669011e1028c52806700cc3c940458b0e17a2021c73301521db201cc2fb0d5d00ce01c8315008601340ae8045031200cc5e880610332014c0ca8047032e0d1c241847b09fa170c02585d900a2304a025c315182206ec112877680670c5401c815d009a010c022819900a60654023819700960d1c241847b0692013c60e84fd03122f540cb84cb00c2122424180550066080c3ad8669183e00fc2a384710a810156244847b036a06f4296852b16660e8c17188170c161e142ec82491845013e01c815d0086013418a804503120d245ea819900a6065402381970096013c3348547025e041c5ce405397f60d245ff40518992092430d404f837e00ca01cc043062e01340278bd3030a2ff40bd8bb3031230642eb803900a1013e18b8043009e04445fe404f809e010c18b8bb3062a301c083810d17262dcc12380bd04461a5413d4051821a2dca027c34700860c5c18a8c07009a065460c835507a63052026c043068e007c00b808480972fc41a48be8808f0c5c18a870b176901160228c090696306a022c34f06923032021c34707a60c5c18a8043160e2c2c1a48b0c80870c5c18a804306a20d5c6034043862e0c54604834d182901061ac89d6807f0b8410481a4807702ac09d4037862e0c5427d808306e900be23a847f0a5900361ec89f71759000e0068003158100162d38404800700bc001800508da00dc2bb823115121b1402183d10be617d4193803b0b9a175c56d84cf159d00ee4a889590c42255a01bc003000a11b40178231173217dc15e85f305922e3c5cb823906d20d9c1ae839b0732170c4db8acf15622b4c2ba85dc805f000c00283c3005e12d4025842508620fc45cb839b07320b3415e830d03ad00be0028037171e0d9c5678005006e2e3c1b38003151200bc2f488b8806f000c002846d057a0b245a24035917a188445d4031880e16ea006c003116e00261e388a8800b00fc0048031000a01d419580348013003401f8031000a00d4021800903a2125401b8a6b149e015402286e903b603cc5524037806a00340218005007e00c400481d106361a94372841314b10026004803f0062001401a83bf00c6031c0668a0700d62772004c00d000a00d41df80630086000c2fc85f5092a00dc5278413008a1b8c0ed854700120e3c4e9838300d611d44fc82dd0a922a9201bc043000a003401a831b0d4a1b94209803f0062042c234400d808e2b4a004c00500ea00fc0188035077e0de401a83bf00c6010c001889a800b00d41df806300120b3415e8133000a12a40188a9313620ed40068047156a075c1c580371572256c057804c806f17e42fb8036801b0014004803113620ed40da8a93095200d41df80630086000c099805d07062ad44ea849d0716003435386f10bf217dc4728ab9006f13343cd8490800b00d41df8009000600144d88ab3008200dc4ea88f900ce1a6401d4037806e010401a83bf00c6000c0e5812711f100ee01a800901ae2a4a01bc03500122a4c5598047156a01041df80630086000c537803713aa00ec52980f50fb627f201dc0090006010c01a8a931566011c55a8a6f006e27541df806300762ae4057805f009b0ec44fe403b800603840a24037893209040608037157203844fe40378d32035a002c005006e00ec02385f9047a2b92023c035077e018c064403b806a0efc031800300762a844f8805d13a6033c535403b897200d402184990076139c37286a5071a000c21a842b084a10c4098403b8b86015c18b85f9086a0b3c215842502662b4c56c84af0b8e034201bc005006a0efc031800315ba27c402e89dd019e29e2002c005006e2b3c54d813300760a142598ad9026600ec14284b3086210941f6803507160efc031804707ca043450e40478006228201dcad5006a0e2c24a8a59026617dc2fc831709ae12442598035077e018c00184250be610c425f803b04ee229c1f685e9114222942ae8ad8807704cc2fb85f9062e135c24884b3006a010c01d862d0d4a1b9427385d115b100ee01d8149151100de01b8034800b00d40028037935e0e2c1df80630006228a002c035077e018c021800300822b3c002815903fe125429882cd058a00dc3ed81fb13f2224402c8a4e806f07fc28a82cd057a075c4e9838f03822362002ca9b006e12cc5678431084a0fb401a838b062212e424a8509077e018c02185f315b20014190879712c61a8c35286df0dca1564415400587160c4425c84950a12) (ReplayFast.packedGroup 6 0x3b604780cc81330c1c0bd812e804f00540118099004d02fe10080ad14a1009e097802700a3081c3a14027825e0c1c2f982e30d86062c0ff800b02c611f400a820b004e04340838197010605a402880bf01da15bc1998639077e057c543816f0ea21c6c0b68a5082bf1c74046875281db089c0af87e102fa1cc205fc2270266273c4e0817102d9009e097820b044e0b8c21684510c16122c24289b5033e009c27d897f0f5e188c3db4027890a11f400a802709fa170c2b785710bb203b40c680bf1405063609a8133139e272c4f1817104f9062e2f9848b08fa00f417183070d86109c2968bd68313116c261411d85aa04720b4c139026623ba0b1c30d025f04dc09982e303a600f2082c3cb0f31033609e80a90fb102ce14a83f4814303c44b84081878e033201ec1390266028415a803d020a0a6c11a81690102028417d818c8103028401e8105056a04e4099829b046e08d4081857101660bf409a80810bb2058c0c4410581420bf43db803d0532123c05082fd05f212142dc80b3007a0ad409a8139026608d40c5818f142e0414040c193025e02045c0412f849e04bc5e0419397ca04bc5c6418f826a1d1c2c78be5025e040c5c6418b81420bec0c5818d8e72080439b418b942e00f409980a1056a04e44f540b3816602820b4c10d142d02ce17c8782807b00f405082fd031a1eda01ec0a1007a0bec39487270e56069c16982f90e5a0bac10782fd0e6a17bc3978713022e196c5ef403d81420bec17c82fd026a0074099802302d21dec3b0878d0ee61d3401e82a1016602a41008b49169a2d441238b3d0446041459b416981420bec00e80230166046417c82eb032605a40cc81950d5a083c2f786610d0a062a0b4c1190326028417d801d004602cc17c8015013206640b48753031e1c720ccc015004602643a8871b031f080405489e682d317bc08c820f02d2028417c82eb03321a142b7818e8327028417d80230bde0be41758015004e04cc3a787710ec61d94169820f033615bc3b380ed0e3202641bd808d01be064a0cdc2fb0ede188c3b441998f161d7c4c88778832b1e1c31187808327194c58a81b7162d063e05082fb05fa1d843a887270e9e1d5438b868d0ca630c4356418b8eba188c3ab41698cc21ab2050c169014217d40c7818b0f4e187c3d5418f814205a42f985f50f7e1eec31187a88317189431087bc82d302840b482a303150636245848508fa123c31086fc831717cc2fa81898e961d34310874082d308cc0504163852e087a050c015026e007409c802302c60b8c1688007155e14540c180a082c7058c09b801d02720c240b441638eb2058c0c4416985a2117c557416385be06340b18135027204cc22f81930316087c27d8195031e176430087830f661c7c083873102d216a4317879e832b17f43d9419388fa123c0998581031e06540cc81bf03262c720ccc5150266064c51741958266070c0e08ba5032717f42e987ba831f063c0e181c11755063e59181bf165906360c48309142e1cdc0c5c7150e961d042258b0f0ca630c4392845b0f4a06320c4c137027206241684163800e1b0c0b1818b031e00f609a81330079063e39b8201031b195439c418b8e86058c00a802301320b7c09a8139026606341848107021a01e40c78b21164a2cbc58d818b1631063e09a81330eb206f40468ba3175e2de4123871c831b122c23e852a82c7122c23e852b002a008c04c82df16560c240b18133026a066c5f18bcb175204e4086810700f22dc45c5818b8446127a0c4c015003a008c04c8aae830b04dc09c82e1149a0f84168417f8a4e0ba4526417d81521daa028c135027201420bdc015004602640aa82da82f30f5c03141719386088c4e4416f826a04cc0b782231442091c51c416f9426091c508416d8e5602a43b14169890a0074194840a82c71cdc046871482bf1c8c046875c82bb108c289410181b20402065c57d0d71030e0618a7114da2bdc0658b1282b70f1c46e4019878e218a007c019001e026a0acc45d078a0ce41de415383620e020a8c5a10a7a257a0a7c4a518ad05360248618829316c42d68042827b116c3d24131811a05c45ef4123878e24fa030c0610245018e22380df00c504be1258247179902065c6824916f501f6040807d005504ae305841f084e186436180c4824f0ba433f86a118d21474021404989aa31a42868048823f16941a2411b88b6269c2334017802e19c208ac0171481043e00b856480b7005c02d410b802e05b207ac01703dd03ce00b857281d3005c1b240e1802e0b2a06cc0170c89032600b86b2818b005c08d40b7802e036205ac01709e102c600b83ae813b005c0744073802e2f82036c0170f9d012600b817e8087005c248402b802e00aa018c42b0bea10c40c78030806f0bf430e4033827e1402010c017004207ba014c2870d79005e04e80170f61009617c8036803f0a0c36040178066120c014801f002e009402180b505520a2c53a4043816e00cc06285c3090611ec0368209061a13fc2418489091a11ec02480430fc101b62e1800b0c4a1ed4058806d00e502f617e80bc818b0bec1028504816b00cc05b801f004a02d41cb403785062c7a019c745006e07fc01983bf0192002a01bc0c500160bf40588033006e0f4a062c09d0542002c18782e30189036e08c85ef05ee079a058c0b10f61)) (q (ReplayFast.packedGroup 6 0xbac04b81cb015a116c0968661187e01fc109843900f6079c036814f01f901fe0aa807f133a28fc19380e500da0cfc07e816f06e901fe2c1807f12ce206c3468938802700140098bc9001a02e41e881d6816724ac3118926814f01ac53d811a80eb01d4493404188ae0eea009c0b905c201040098111014d004e02082e10282151417e830f0532004a053c30f05fa1512009c00705c215141e8846505fa1864061801303b501ee14b84ee80eb18944944041800a0b840ff8209016a15144a683d1010e17d423282fd0b32186402285b10e0611dc34b830d0166042c08086090b0a109c251822b014e0764007804100ea01ec05687e0808301041bb8403022501060438329065e010444f40d5829a22e205ac2c1035a0112059c1cb0166189440e892901da25aa059c969124e03b440d407f930218944c1407b9062035444540458a8a31ec5e740359172189445d4007800e30bc28a8c72801b07343118c28800b0b84424800d02aa001417082a5061e0b0402c80b9010e0f442a2815d006a169c268840b020e297a01ac6a101b2108c05985630c060752006c00500b20a94006803505c202e402c85450f8e314427d81f3010605b41e88174801b0b8400282a5008a1f1c02c81dd006a0f4c05c854500fe13e427a821902da02d403d8107021a0dac319800c816b0f4c05c8a5e80ff179c2f4807f0b4e05ec05a816d066205d4083810d16be00320bac0c30342003c0ba4045800a0b8415280590f8e049c0228034824f02e41e981dd03ad011627d85e7024e011207fc9530c422552022c5e70bd20114259889881f30f1c060c9790c4225ea019c5f703a60302002c05905c2080c2a2830d02ba001427980d9006602ce30480ff0bc500ce21185630c0618340e8400580b215140ae815507a202e435085f3041200cc28085e308fe13442b8840b000a2f5c0e78307020e02cc07c854f13460722002c421083e001210cc149016a178a101c20900b200d20fec62112d500ce2d3803283f708ec4c1415d8d42179c2a685a70292065406c81ad02b9011e10281a905c22edc02341f785460a4a035c45b00d501162a6804483e70a8c628882309f62264259814883df05242f341e38796243209ac9f30ae2078c2d381348197113c06541e781d628fa0f1c19503e907861e58804818b114406241df813a01da0eec3c7079a253a036c06d012a0072013c5f50352009a0edc5ad0bea076c10d880f01e5076e23a847908ee086c31541d7815a2d820eac5130045074e292851f004501b6036801c810f0f1c1e5895a8083106c02080871809074627984f7004507361e383cb12b903fe2ce819480db01b4044402981fe00a20e5c8790c4a21da0c9c87b0c4221e20a0c2f911c5033e06781c505fa091445940cf82860b8c424814302aa205443682a50ade064c4be891d03fe22cc09e8661187e1a3449a8141019d008607a8a47004107164c58623131d070e02185e283831a8402841bb887e0c74233808507250696028895e80d701ac09e41958a4614740114193923a20544b280ed10d9050e4c68987037606540d28193116620541fd88e112e621b415b8bdf08ae02ac3298c31025221340778143128506fe0bd8050834b247410088e0832b261c0dd82e103fe06540c981a5116506f613185531475049616a812481db0f2c07641bb833226320d8c00f0fad06660d88199001506d622d81b4833306640c941b7840a0a641dc4199801606dc43688e1102a02343498973015606620dbc2a502e106c60d88193130d06d622b885e836306c40ca89868363002c40a819f007e22ca0cbc19717f1067e436845b123a23843d2819d907e2f7a0cdc2b70711017e100805e833319240c34197815202ac488418f840a063a0cac621131d064e312898a82970a7c0a5418f85360ee20c6c2a513f505fe10c8c548293169c2ce802282730f7c39d4137841e09e41144135853e178a085c44f021500b6016801d065a0fba031c55f00c504ce16f8704825f0b9c2b8880c815b04bc05680a910c504be48a80ab109d049e0a08898822b116422d886a820b0bf417184510209043e15f8c46802b00540c64105802a0412085c015025d040600a813880ef005403b40f5802a040203ec01500f903ce00a81488093005402440d9802a049a010c0150041031600a8114816b0054087405b802a016a058c0150215027600a80f4813700540794073802a0362028c0150189010e00a80b4807b0054058402d802a0272015c01500e5008e00a8042803b00ac00ac01d0e8600f4242847d026a00540998023005a0b84150809b033a05fc0d28192805b007409b81330d1600f200ec051001600b400e818e8327002c0c7c7b30c421eda016c30b005a10b4200848b090a150a0c6c2e300b5062e132826105a106162cf821904dd05f622380df07d105ee09f86c682170a2408540bf878e02fa050c2ef014101061aa804082e30b84370401f85f2007a0b7c4a50b11038616080e081830af4060416d8a3e19020b4c2ff04ad042e17f810a82c70a7c439415f851e14da070c2cd01c101de232807702a605220a6c623117904e6232812f85c60bf4082c14d0801026644983c3009d00b609b81390bea0bf4168402786060b4200ec5f3002a007401382e901321b0c0c281ff001608241028155005a041439f87250e2a) (ReplayFast.packedGroup 6 0x4fc5048401005e14b4243850f00f21702065c19d0c790136521804c805316ac01440918122265441d401385f6035c30c853d0a76107c00940c388aa06d201bc53d0b6200da05ec1cd0061000e1088137000608da036c7a300da297a049c2df029d01464a4862112950096037800f004a21b4028818911c1014600780250286259414c82df00ae060c0e28515017a20540ff815311c10096028800f01fa0014012809303120532012c0ed070a032c22d843f0226030c0fa85710a2a062446f808f004a234c153887e81db0a6405e81ff000a03b4089c1890fc903f6007800510861f44053c0bf10c5014602880a7001d038e0fe896c819f05744b640c3824e02a400682010de9029e05380050186194c618813c818720142218168814f001422d80a701861e940a68661187e2f7c0b740c385be070402b8183034e08040d2812c814f1194082809380b20014179845b02122f243d280a9034e08040e34051801e01440028093000a016402b80fd0c42211c3ea80bf10cd01460028051012720ec3e480bf10b101460988465020a072a00fc443087a1f3200bc443087a2042007c8f1002e003c028801f0fde110c049884f00de0bdc08681f50d4214740c0811b01c603c447f40938fde110c00f8853125a07d402b86a1026a1474487892301c60f2c48280f1014d01462fd810c803f213c3f780ad088624ac46481450275003e00b800f007e007c427806f019e23fc22082ef01e2075200fc017001e0a7c0288928801f005c007801f109d015617780f10235007e02c82fd00ce07fc0cc85f505be1fbc46485a90ca630c42da88ff003e0152007c01700b2170c08980930886030c0b6812f161e194c61885b502ee003a097c8cb0ade2312061c0170226024c22182fd00ce082c22d8165032a030c007c5f505be240c007801f8566013400f842d0315030e1f182fd00ce082c0fa86670ae2015c0978147054e027c47b81e3073e23d41ea80c302fd065617780f1023606060f180571251059602c8921118e07d42b88057011a1454153890b004a241a049c0590fe21fb4049816500ae078417780f1087a046a089c05910a220d442587c500ae11542218b0f03c6044a0bbc56f025e23ea0b2c7f10ade1faa049c7f1025e1fa2028c5710cce04ac0fa86a1083e0afc28e819500a217842668614804b0f240dd401d8602150c30b4017909e01d404980b3124e0bf416f8049053202f405185f31236247405088ff04220594012801d0b6616bc1058305002d059607781ce803b0b7c17e80490be601e41088299017a009435a85b302ca05dc0c08237003a06cc015409388b6032c0eb80b30fde11940828005121a0f2c23386d9187e024c46441d7888610f43f541d582ce046a0e7c45b123602b448a843d0252094c04041cd98c22f7a0e4c3cb1261070e49e8621127507060aa8057024d06e6100815283570f3423341a58a2a00ca09cc2e50271061e0d5808882cf0f1c48a4163878e24ca0acc3c71015054e0d3803282730a7c2bb8163152217a42f182150d0103de04082ab02b103ce08c82ef0bda16d43308c3f0c6206e40c3402d889a00b2073c0f7042d0126213842d009226ca062c29102ce2da2030c4470422060411b80dd0aae018205dc0f1122616d203bc0770a3614840ef80f30ad604e203bc4510c1e18ec062857b0a7a01da02dc29d0d121ffa011c30308a6039c02d82b7017602740a980228177158c05d40e788fe14f40d240738a361484039404980921862071c571052a070a00ec0e301ce00720d8c85d100d06b640385a5052a026c2f141a9813a2f62023c2b30b4a201c14a8429083e14f429d8047004615b42558606832b108428e81950c0607042aa41a18c5e024a031c3d700c50616077818482ff0c74598401f850616943e3880703d2144400f41759272188c49e412d825a207a067c807009a033c02a41739036189440e416f903e188440e401f98f6150c26c801e82570b942fa857103ea1a8428e812a82db248448c856f123d05a658788d882bb188c4b44131826221ea0a7c29703d9053631b88ea824f23ac31188e680f7049c03d404198be01020a2c83f161d01060558040826f0bfc38241338782218a098c62310ed04b6311881a824f188c310899682273184018410d92561884494410b91be04dc46840e58a2a0392084c8e90c4a239a03dc07b1331041e08b865b161d03f63e98865017e211206cc0d9101103962ab8a9481b315bc401409181221f0a067c4d900e1031e42180930fa1030e04780910fc501061e0804080f30be4099406f800a033a023c59f02fd00e6148807880670b6409840318886119a00dc4c10a69004e173802b0c15003e481805511e5001e173857b0c1100160098005000e031c00d81b7001e01bc00887d7008d003e0b8810905c208140a081b705f606a4205803103e2003a00dc17105f608140d482e1072e00e426c825b006606dc0a081730e02102c00d800f90ea10cc1684007802605c40638111000e00440d881b7008d001e009839707a2081406180c702e2001c17d81a905c205140b4800f02e5031e17083fb002502d6055891680db2d540638b0280270014009815500da00d204bc3c7010725e4312897680ff2524312894680f7188c312899a80db004c0aa800505c2082409382a1010602e418782bf0582))) (q (q (ReplayFast.packedGroup 6 0x4743298c310f4a21a202ec05d014e213a02ecbdf0ca630c409e805d015a04ea02ec0111255016e02380530ade0a941718155002a060c22984510a36182c2ab805b11be05e4470814903ee179c10584d1061e102c17580ef00ba20ba02dc04705c61144305855703061454029856f054a06e45ef8657187e1aac36c891b02f2016c083813480b7242408d891c80a7011c17180110166014c067811d0ca630c409e813080a700440c181550a2a06e40934047802205bc03d82a5008e05c40a68bdf0ca630c40c9805300ab014442680c080a7004403d82a5008e05c40a6819301822f7c3298c3100762f7c32c864b0ca630c404682fb08b60f1c05580d3025207fc077830f033622f2023c0110326116c221807b021a1e943308c31187e1b5c08e893717be049434680e301ba053404581fb00de008c07f8327147a03b41ed83dd0172147c0e981d1012a179c03e84db06e9011621f8395010a0202020c455017900e608e8bdf02b9008e22a81aa80430f5c0688466803720744748979017e24a2008c01b00220b840c6803f0fbe004401f882f0022081401f80091112110c035401b802200e4171856f00b2006c02380230fce036404380c3018e1f7c10e8063006204ca00dc01100720b8c0c6820b0042004401c82e3031a07fc2b785fb00b2170c3088627002e1c3c3478041102a1f943e887ef0fea204402980a905e603c42f8805b067601ac1e3801a808315bc02c804100c621b2020c21d026e0104421813f01ca06e2020c0cb00d100e600882a500b2050c22a82fd0072010402f8055008a1f4202ac44100e601b4038815900aa1fd2039c151054a0bf403f80d70b1605ec2cd80e100e601c403a87f480e7234405d815700e621fa03fc53b013606fc2f140758b6a198c34880f105de083c17e80d70b1609540ab87df00e7081c0fc4071888216a43298c3f18621b642da8081127d017e0208807035a14ec036805f0fa20514434406d91be05143f2405f900e14c4220845500be202c0ac80ab01ee1ff423386d7023e30c40e881850251017e22a814512de0f1c05e404191d221e440e897908862f7c1e38653006230c44c185b5035a252201cc01100b2050c01c85ed08820b5c020805f10ae1f4442180b1109d01a646888df13261f9202fc2d7088202b402f87ef1192059c47f86f5041e03ca02fc4410bda014c0ad806a80a704f433082f30232032c0898684808302e405685a5100e047c266804118a20f4c0ee8b608083082c034807102bd00e64748879103a032c494403188aa02ba010c2b30b4a107c5eb81f7036100762c88c23131201b2008c2fd003a0914417801105fa0074122806f0042051c4a3402180a62252008c01d00220a340b8401185fa007412288b900220bf400e8245124a055404383d1017202b45b185d7051a2d5a00ec01d0fa2004400e802100720104171803080831fd40298815101604045e4884d08a214c43328041100900e600e87d100420074008881b0fea014c3f788150fca04040c484511009008601c801d0022056401083d1100a027c1bf8b32807300743e880b9003a004405680390a62100406b841f17ae01cc04383d116c100e63f2880b00be1fba00ec01d10862f7c61f86d9088600be0408862803b004422d801d005e25dc4738039128d00be22d802f00c6040422784510216021c05e402f80a6048c017406392e6250c4708039833a2132017c45b00a602f4468401d803a00441718021005e00c61fd88b8805f021c2cc8443005e00c405e88e08063018c05e88de805f166417e804905c617d4227866f17ae15e42b4802f01d2038404e80d7025e096408781f903da02940ff86f510fd008617181830a42146c010401d803a004410e8039033e030c01880459086006405e403985fa04045e4844f008a2e442868a94806300c44bb88e7017e249a018c05311fe032c468402d8796216a00ec01105c6050410581ff0b32087400e8087005a210c048819714a100b61e8808701720b8c0a081ff0062027c36580cd016a2c4a00ec0b9051a0b8c17e810508a2060c290851b00e610a433780f5003a039c4a680b70902031413880fb020600b41f783a1011100c605c82e3028207fc22180ad0062021c03586f5119100c614682e30306148428d80f510821f82010c28d00420502008c011039601bc22d8097007205c4146807f02e600c42da4039812e072c22d8075027a05cc018cc310dae00c2008c1730212072c17e821d17be194c618813d00ea00d410383fb05420adc15c801100fe2134041401182c20b0c01c86c900222f6a048c09101fa11540928c3f0db2020442c83cb0061057634688d68177083c17780ba8163069c05841538606013c44986cd04ce12d40d44133888611544a0813311be06844b0414f9272189449d414780a622e20a2c56102f104fe434817910a904ce434885b10aa04cc0574137909e23fc00789931235031e00b885b02662a640634007850e084417380070af611aa02dc2f300b504d621e81aa825f0644097404985760122012c21d0049025604a8186825f0b1c0de411b85c6005422981830a3613cc0f74113841e1fd202ec45b00b9041e20b817c81fb110c21f87c881db206420840b1841e0bb40834003842205ac41e80b10e1a06bc00140798cce109c20f805703ea15c42f985e30bd2) (ReplayFast.packedGroup 5 0x1e008800f002a009400080a30042001600b806a8007001c10880c8800300040c980150006000403d80050272204c008818f001e03e40354003802a000403d814d0012024c04c81fb02de0dec3298c310006050c014805480070054000807b029a0024049809903f60bec0b7837b0ca630c404682d905360b7c1eb80410b6a0efc1e5805101c6000c03089d913e210da004c01500020044012800f019605ba000c001039601640a18009007e20ba004c7d11086006402040018002007401f80090022000400a801d031e003c05480270172008a013c81300d5008e17e803f0d9a0a6c0758267009e15dc0a58507007a17a42d0841d16ce2d942fe88ba803b000417e82450069000617e8015003a016403381430002054c02688130036008c1e3815b02b201c44bc402388b6119a00dc6d70db230c461f85b50fea2f7c4684001803a0bf400a806703fe01640a1820b0022003c010813d18621b5c05c801b00021104011402182b6032c0ac40018152005414d85c308b6004403280cd0002190c13986290dd60a042348944803b0bf400a82df02120a64187817303fe025c52880ab0105005600a801110a90056008802105c6007400a81550392004406c806b1092003a00ec01102ea00b4010801502aa0f4417182fd0092009c0b8820500de04440a0801102c624e400e892e802b005400887f302c6116c05e402d80420044007802d02aa24c41e5843f00d500b6008800f027a198461f801517be1fca010c0110386053c010803f1119008600a80110386053c02c81430fe6058c0204015919e0046008804705c600841fd87de8023011c171802105f600b40d181ff005a0a940b880470ade0b8c1fd80150072194c618882f002200ec4544011802222f200ac0470ade0a941718011002a114430585570062237c34681790ca630fc4708c310db2046c2d385e709a2102c077884308b607ac09a88d48063011c17184510c16155c0c185150ade0a940088bdf0066194c61f82ad18621b64417883308c222b40bc81351166046c44e402d808e0b8c1fd801101a900860238011004204b42b78811087a00b40f087ef00d61f42016c0470022008409682a505c605540c184530a3600b43f787d1027a199434387e501520bd41698201034e036c106820f0fea079417c80430d3d00b6008881e8043011c00881170886014c2b7805b00ba017c06f868d0ca6195c61f86ab0db200b42f784590062210c42d802100dd00c634686531862110c09e81e300622322016c68d187e1b642218069005a211c002887108cd01a634686531862110c09e81e3119a00c6018806e80bf004408a891b12c2)) (q (ReplayFast.packedGroup 3 0x1b646188c3f0d3a002440f803b1015002604f8bdf02d2237c090837f00960e4a002c003002a000405180110532002409381c102e20034002800e8013000c00a8011025a2f7c3298c31027a003c04980d48007000400a82fd0012000c0098245105d004e00a80010012000c3e8884317be30fc36c80a3003e00ba004c2fd053204ac02c80788007000400a82fd00920b7c0038013036e000c004801700ee021c049892505322f2401b80770a7600ac1e887dd1171005e03188148013005400080a300120f1c4bb893f014225ba004c0150002028c22d80170036119a003c001002a028c008800f000e0554401808700d5) (q (ReplayFast.packedGroup 1 0x14543e8885b011e01144314003800a000c0984005800200540028057010e000400a800503ea015c00381b70ae2000c28a86670876028c22d84670dae) (ReplayFast.packedGroup 0 0x58001002a000c02b800503ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18163 : (runProg 6 (evenMask 217) (s18163,get4 s18163 0) p18163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  intro h8 h20 h44 h56 h64 h72 h76 h80 h96 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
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
  have good : Claims4 f s18163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5156 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u8 Z1204 8),Z6140,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2233,(R (R Z7713 u44 44) u108 108),Z2233,Z2233⟩,Z3183⟩,⟨⟨(R u76 Z182 76),(R Z5328 u20 20),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u32 32),Z6488,(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R (R Z1439 u12 12) u20 20) u32 32)⟩,(R u113 Z2512 113),Z3531⟩,⟨⟨(R Z564 u79 79),Z5529,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1592 93),Z6821,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2677 u120 120),Z3856⟩,⟨⟨Z1021,(R (R Z5847 u56 56) u120 120),Z1021,Z1021⟩,⟨(R u109 Z1905 109),Z7332,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2994,(R Z4494 u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5193 u20 20) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1315,Z6238,Z1315,Z1315⟩,⟨(R u109 Z2314 109),(R (R Z7800 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 Z3267 64)⟩,⟨⟨(R Z298 u78 78),(R Z5383 u20 20),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u96 (R u76 Z1456 76) 96),Z6552,(R u96 (R u76 Z1456 76) 96),(R u96 (R u76 Z1456 76) 96)⟩,(R u49 Z2532 49),Z3620⟩,⟨⟨(R Z693 u16 16),Z5575,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1733,Z6954,Z1733,Z1733⟩,Z2777,(R (R (R Z4176 u56 56) u78 78) u120 120)⟩,⟨⟨Z1040,(R (R Z5926 u44 44) u108 108),Z1040,Z1040⟩,⟨Z1969,(R (R Z7494 u44 44) u108 108),Z1969,Z1969⟩,Z3030,(R (R Z4680 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5217 u79 79) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1363,(R (R Z6374 u44 44) u108 108),Z1363,Z1363⟩,(R u45 Z2332 45),Z3352⟩,⟨⟨(R u8 Z356 8),(R Z5416 u20 20),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1490 93),(R (R Z6604 u44 44) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2586 49),Z3684⟩,⟨⟨Z920,(R (R Z5689 u56 56) u120 120),Z920,Z920⟩,⟨(R Z1813 u103 103),Z7059,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2835 u120 120),(R (R Z4294 u20 20) u112 112)⟩,⟨⟨Z1111,Z6030,Z1111,Z1111⟩,⟨Z2032,Z7567,Z2032,Z2032⟩,Z3051,(R (R (R Z5057 u20 20) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5287 u79 79) u103 103) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1400,Z6436,Z1400,Z1400⟩,(R u45 Z2397 45),Z3462⟩,⟨⟨(R Z483 u12 12),(R (R Z5495 u56 56) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6664,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,Z2626,Z3767⟩,⟨⟨Z967,(R (R Z5798 u56 56) u120 120),Z967,Z967⟩,⟨Z1850,(R (R Z7145 u44 44) u108 108),Z1850,Z1850⟩,Z2965,Z4366⟩,⟨⟨Z1158,Z6092,Z1158,Z1158⟩,⟨(R u109 Z2122 109),(R (R Z7636 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3100 u128 128),(R (R Z5087 u20 20) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5163 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u96 Z1238 96),Z6154,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2238 u108 108),(R (R Z7741 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3206 u128 128)⟩,⟨⟨Z244,(R (R (R Z5336 u20 20) u56 56) u120 120),Z244,Z244⟩,⟨Z1443,(R (R Z6508 u44 44) u108 108),Z1443,Z1443⟩,(R u113 Z2516 113),Z3542⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5547 u56 56) u120 120),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z6848,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,(R u49 Z2682 49),Z3874⟩,⟨⟨Z1025,(R Z5856 u112 112),Z1025,Z1025⟩,⟨Z1931,(R (R Z7336 u44 44) u108 108),Z1931,Z1931⟩,Z2998,Z4504⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5200 u20 20) u79 79) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1330,Z6256,Z1330,Z1330⟩,(R u109 Z2318 109),Z3318⟩,⟨⟨(R u8 Z308 8),(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u29 Z1468 29),Z6564,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2552 113),Z3637⟩,⟨⟨(R Z746 u16 16),(R (R Z5582 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1750,Z6974,Z1750,Z1750⟩,(R Z2781 u120 120),(R Z4198 u79 79)⟩,⟨⟨(R u93 Z1070 93),Z5964,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1974,Z7507,Z1974,Z1974⟩,Z3034,(R Z4702 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5227 u79 79) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1369,Z6404,Z1369,Z1369⟩,(R u45 Z2338 45),Z3393⟩,⟨⟨(R u8 Z363 8),(R (R Z5427 u56 56) u120 120),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u93 Z1495 93),Z6620,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2590 49),Z3715⟩,⟨⟨Z925,(R (R Z5703 u56 56) u120 120),Z925,Z925⟩,⟨Z1819,Z7083,Z1819,Z1819⟩,(R Z2839 u103 103),(R Z4304 u20 20)⟩,⟨⟨Z1125,Z6046,Z1125,Z1125⟩,⟨Z2041,(R (R Z7571 u44 44) u108 108),Z2041,Z2041⟩,Z3056,(R (R Z5064 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5294 u56 56) u79 79) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1406,Z6454,Z1406,Z1406⟩,(R u49 Z2490 49),Z3488⟩,⟨⟨(R u76 Z500 76),(R (R Z5504 u56 56) u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1535 93),Z6692,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R (R Z2650 u20 20) u56 56),Z3797⟩,⟨⟨Z972,(R (R Z5811 u56 56) u120 120),Z972,Z972⟩,⟨Z1857,(R (R Z7152 u44 44) u108 108),Z1857,Z1857⟩,Z2978,(R Z4402 u112 112)⟩,⟨⟨Z1175,Z6108,Z1175,Z1175⟩,⟨(R Z2159 u44 44),(R (R Z7645 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R Z3104 u108 108) u128 128),(R Z5103 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1281 93),Z6170,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2297 45),(R (R Z7751 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3211⟩,⟨⟨(R u8 Z263 8),(R Z5357 u20 20),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u76 Z1447 76),Z6534,(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u113 Z2521 113),Z3575⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z5560 u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6889,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2720 113),(R (R Z3958 u56 56) u120 120)⟩,⟨⟨Z1029,(R (R (R Z5863 u56 56) u112 112) u120 120),Z1029,Z1029⟩,⟨Z1943,(R (R Z7346 u44 44) u108 108),Z1943,Z1943⟩,Z3009,Z4568⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5205 u20 20) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1348,(R (R Z6268 u44 44) u108 108),Z1348,Z1348⟩,(R u109 Z2323 109),Z3327⟩,⟨⟨Z320,(R Z5402 u20 20),Z320,Z320⟩,⟨(R u29 Z1476 29),(R (R Z6576 u44 44) u108 108),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2556 113),Z3644⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5621 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1761,Z6993,Z1761,Z1761⟩,Z2787,(R (R (R Z4238 u56 56) u79 79) u120 120)⟩,⟨⟨(R u93 Z1083 93),Z5996,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1987,(R (R Z7524 u44 44) u108 108),Z1987,Z1987⟩,Z3042,(R (R Z4712 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5233 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1383,Z6414,Z1383,Z1383⟩,(R u109 Z2363 109),Z3427⟩,⟨⟨(R u8 Z372 8),(R (R Z5450 u56 56) u120 120),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u93 Z1499 93),(R (R Z6634 u44 44) u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2604 113),Z3737⟩,⟨⟨Z932,(R Z5780 u112 112),Z932,Z932⟩,⟨Z1825,Z7107,Z1825,Z1825⟩,(R u113 Z2933 113),Z4318⟩,⟨⟨Z1140,Z6060,Z1140,Z1140⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R Z7590 u44 44) u108 108),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,(R u64 Z3063 64),(R (R (R (R Z5069 u56 56) u78 78) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5302 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1410,Z6462,Z1410,Z1410⟩,(R u49 Z2501 49),Z3496⟩,⟨⟨Z531,(R (R Z5517 u56 56) u120 120),Z531,Z531⟩,⟨(R u29 Z1566 29),Z6719,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R (R Z2654 u20 20) u56 56),Z3813⟩,⟨⟨Z985,(R (R Z5823 u103 103) u112 112),Z985,Z985⟩,⟨(R Z1866 u108 108),Z7233,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2985,Z4414⟩,⟨⟨Z1182,Z6122,Z1182,Z1182⟩,⟨(R Z2185 u108 108),(R (R Z7660 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u45 (R u29 Z3125 29) 45),(R Z5113 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5186 u78 78) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1293 93),Z6194,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2303 45),(R (R Z7776 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5362 u20 20),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u96 (R u76 Z1451 76) 96),(R (R Z6542 u44 44) u108 108),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,(R u49 Z2525 49),Z3589⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5566,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6912,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2757 u56 56),(R Z4134 u78 78)⟩,⟨⟨Z1035,(R (R Z5870 u56 56) u120 120),Z1035,Z1035⟩,⟨Z1962,Z7366,Z1962,Z1962⟩,Z3024,(R (R Z4606 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5212 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1356,Z6350,Z1356,Z1356⟩,(R u109 Z2328 109),Z3335⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z5412 u20 20) u56 56) u120 120),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1486 93),Z6588,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2576 49),Z3651⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5647 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,(R (R Z7046 u44 44) u108 108),Z1770,Z1770⟩,(R Z2810 u56 56),(R Z4258 u20 20)⟩,⟨⟨Z1098,Z6008,Z1098,Z1098⟩,⟨Z1999,(R (R Z7547 u44 44) u108 108),Z1999,Z1999⟩,Z3047,(R (R Z4720 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5277 u79 79) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1390,(R (R Z6424 u44 44) u108 108),Z1390,Z1390⟩,(R u45 Z2385 45),Z3455⟩,⟨⟨(R u65 Z440 65),(R (R Z5477 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1508 29),(R (R Z6644 u44 44) u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2614 113),Z3759⟩,⟨⟨(R Z957 u20 20),Z5787,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1834,(R (R Z7121 u44 44) u108 108),Z1834,Z1834⟩,Z2947,(R (R Z4354 u56 56) u120 120)⟩,⟨⟨Z1146,(R (R Z6074 u44 44) u108 108),Z1146,Z1146⟩,⟨(R u109 Z2110 109),(R (R Z7614 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3080,(R (R (R Z5080 u20 20) u78 78) u103 103)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z5308 u56 56) u79 79) u120 120),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1417,Z6472,Z1417,Z1417⟩,(R u113 Z2508 113),Z3505⟩,⟨⟨(R u76 Z542 76),(R Z5524 u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z6741 u44 44) u108 108),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,Z2669,Z3823⟩,⟨⟨Z1017,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1017,Z1017⟩,⟨(R Z1870 u108 108),Z7315,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2989,Z4462⟩,⟨⟨Z1196,Z6132,Z1196,Z1196⟩,⟨Z2209,(R (R Z7671 u44 44) u108 108),Z2209,Z2209⟩,(R u109 (R u93 Z3151 93) 109),(R Z5151 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5158 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1223 u20 20) u32 32) u56 56),(R (R Z6142 u44 44) u108 108),(R (R (R Z1223 u20 20) u32 32) u56 56),(R (R (R Z1223 u20 20) u32 32) u56 56)⟩,⟨Z2235,(R (R Z7715 u44 44) u108 108),Z2235,Z2235⟩,Z3201⟩,⟨⟨(R u76 Z187 76),(R Z5330 u20 20),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u96 Z1440 96),Z6496,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2513 113),Z3536⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5530,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1594 93),(R (R Z6822 u44 44) u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2679 u120 120),Z3861⟩,⟨⟨Z1022,(R (R Z5848 u56 56) u120 120),Z1022,Z1022⟩,⟨(R u109 Z1906 109),Z7333,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2995,(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5194 u20 20) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1321,Z6244,Z1321,Z1321⟩,⟨(R u109 Z2315 109),(R (R Z7801 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 Z3270 64)⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R (R Z5386 u20 20) u56 56) u120 120),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u96 Z1457 96),Z6554,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2549 113),Z3632⟩,⟨⟨(R Z694 u16 16),Z5576,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1735,Z6956,Z1735,Z1735⟩,Z2778,(R Z4178 u78 78)⟩,⟨⟨Z1041,Z5954,Z1041,Z1041⟩,⟨Z1970,Z7496,Z1970,Z1970⟩,Z3031,(R (R (R Z4694 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5218 u56 56) u79 79) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1366,Z6378,Z1366,Z1366⟩,(R u45 Z2333 45),Z3355⟩,⟨⟨(R u8 Z357 8),(R Z5417 u20 20),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1491 93),Z6612,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2587 49),Z3688⟩,⟨⟨Z921,(R (R Z5694 u56 56) u120 120),Z921,Z921⟩,⟨(R Z1814 u103 103),(R (R Z7061 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R Z2836 u103 103) u120 120),(R (R (R Z4298 u20 20) u56 56) u120 120)⟩,⟨⟨Z1114,Z6034,Z1114,Z1114⟩,⟨(R u8 Z2034 8),Z7568,(R u8 Z2034 8),(R u8 Z2034 8)⟩,Z3052,(R (R Z5058 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5288 u56 56) u79 79) u103 103) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1401,Z6440,Z1401,Z1401⟩,(R u45 Z2398 45),Z3463⟩,⟨⟨(R u76 Z488 76),(R (R (R Z5499 u56 56) u112 112) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6668,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,Z2628,Z3793⟩,⟨⟨Z969,Z5800,Z969,Z969⟩,⟨Z1851,Z7146,Z1851,Z1851⟩,Z2973,Z4370⟩,⟨⟨Z1167,Z6094,Z1167,Z1167⟩,⟨Z2136,Z7638,Z2136,Z2136⟩,(R (R Z3101 u108 108) u128 128),(R Z5088 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R (R Z5168 u56 56) u78 78) u103 103) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1250 u72 72) u120 120),Z6156,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2239 u108 108),Z7742,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3207 u128 128)⟩,⟨⟨Z247,(R Z5337 u20 20),Z247,Z247⟩,⟨(R u96 Z1444 96),Z6512,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u113 Z2517 113),Z3545⟩,⟨⟨(R u76 Z599 76),Z5553,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R (R Z6849 u44 44) u108 108),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,(R u49 Z2687 49),Z3875⟩,⟨⟨Z1026,(R (R Z5857 u56 56) u120 120),Z1026,Z1026⟩,⟨Z1936,Z7338,Z1936,Z1936⟩,Z2999,Z4506⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5202 u20 20) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1342,Z6260,Z1342,Z1342⟩,(R u109 Z2320 109),Z3319⟩,⟨⟨(R u8 Z309 8),(R (R Z5395 u20 20) u103 103),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u29 Z1473 29),Z6570,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2553 113),Z3639⟩,⟨⟨(R Z747 u16 16),(R (R Z5583 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1751,Z6977,Z1751,Z1751⟩,(R Z2782 u120 120),(R Z4202 u79 79)⟩,⟨⟨(R u93 Z1076 93),Z5968,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,Z7509,Z1975,Z1975⟩,Z3035,(R Z4706 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5229 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1370,Z6408,Z1370,Z1370⟩,(R u45 Z2339 45),Z3395⟩,⟨⟨(R u8 Z365 8),Z5429,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u93 Z1496 93),Z6624,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2591 49),Z3716⟩,⟨⟨Z927,(R (R Z5704 u56 56) u120 120),Z927,Z927⟩,⟨Z1821,(R (R Z7088 u44 44) u108 108),Z1821,Z1821⟩,(R u49 Z2895 49),(R Z4306 u20 20)⟩,⟨⟨Z1133,Z6050,Z1133,Z1133⟩,⟨(R u8 Z2045 8),Z7573,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u64 Z3057 64),(R (R (R Z5065 u78 78) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5297 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1407,Z6456,Z1407,Z1407⟩,(R u49 Z2491 49),Z3489⟩,⟨⟨(R u76 Z501 76),(R (R Z5505 u56 56) u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1553,Z6696,Z1553,Z1553⟩,(R (R Z2651 u20 20) u56 56),Z3799⟩,⟨⟨Z979,(R (R Z5812 u56 56) u120 120),Z979,Z979⟩,⟨Z1860,(R (R Z7155 u44 44) u108 108),Z1860,Z1860⟩,Z2979,(R (R Z4406 u56 56) u120 120)⟩,⟨⟨Z1179,Z6114,Z1179,Z1179⟩,⟨Z2182,Z7650,Z2182,Z2182⟩,Z3105,(R Z5108 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5176 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1286 93),Z6182,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2299 45),(R (R Z7752 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3216 64)⟩,⟨⟨Z267,(R (R Z5358 u20 20) u112 112),Z267,Z267⟩,⟨Z1448,Z6536,Z1448,Z1448⟩,Z2522,Z3581⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5561 u103 103) u112 112),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6893,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2731,(R (R Z4122 u78 78) u79 79)⟩,⟨⟨Z1030,(R (R (R Z5864 u56 56) u112 112) u120 120),Z1030,Z1030⟩,⟨Z1947,(R (R Z7363 u44 44) u108 108),Z1947,Z1947⟩,Z3011,(R (R Z4576 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5207 u20 20) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1353,Z6272,Z1353,Z1353⟩,(R u109 Z2324 109),Z3328⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R (R Z5404 u20 20) u56 56) u120 120),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1483 29),Z6580,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2557 113),Z3645⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1762,(R (R Z7009 u44 44) u108 108),Z1762,Z1762⟩,Z2807,(R (R (R Z4240 u56 56) u79 79) u120 120)⟩,⟨⟨(R u93 Z1088 93),Z5998,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1989,(R (R Z7532 u44 44) u108 108),Z1989,Z1989⟩,Z3043,(R (R Z4714 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5234 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1384,Z6416,Z1384,Z1384⟩,Z2382,Z3451⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z5469 u56 56) u120 120),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z6636 u44 44) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2605 113),Z3738⟩,⟨⟨Z933,(R (R Z5784 u56 56) u120 120),Z933,Z933⟩,⟨Z1828,Z7110,Z1828,Z1828⟩,(R u113 Z2934 113),Z4322⟩,⟨⟨Z1142,Z6064,Z1142,Z1142⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R Z7598 u44 44) u108 108),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,(R u64 Z3065 64),(R (R Z5071 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z5303 u56 56) u79 79) u112 112) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1411,Z6464,Z1411,Z1411⟩,(R u49 Z2505 49),Z3498⟩,⟨⟨(R Z533 u12 12),Z5519,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1567 29),Z6723,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2662,Z3816⟩,⟨⟨Z986,(R (R (R Z5824 u56 56) u103 103) u120 120),Z986,Z986⟩,⟨Z1867,(R (R Z7258 u44 44) u108 108),Z1867,Z1867⟩,Z2986,Z4418⟩,⟨⟨Z1184,Z6126,Z1184,Z1184⟩,⟨(R Z2186 u108 108),Z7665,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u109 (R u93 Z3141 93) 109),(R (R (R Z5123 u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1304,Z6200,Z1304,Z1304⟩,⟨(R u45 Z2306 45),(R (R Z7797 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5373 u20 20),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u96 Z1452 96),(R (R Z6544 u44 44) u108 108),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u49 Z2526 49),Z3591⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5568 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1712,Z6927,Z1712,Z1712⟩,Z2768,(R Z4138 u78 78)⟩,⟨⟨Z1036,(R (R Z5871 u56 56) u120 120),Z1036,Z1036⟩,⟨Z1963,Z7368,Z1963,Z1963⟩,Z3026,(R (R Z4608 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5213 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1357,Z6354,Z1357,Z1357⟩,Z2329,Z3339⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z5413 u20 20) u56 56) u120 120),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1487 93),Z6592,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2577 49),Z3672⟩,⟨⟨Z883,(R (R Z5648 u56 56) u120 120),Z883,Z883⟩,⟨Z1788,Z7054,Z1788,Z1788⟩,Z2828,(R Z4260 u20 20)⟩,⟨⟨Z1102,Z6016,Z1102,Z1102⟩,⟨Z2001,(R (R Z7548 u44 44) u108 108),Z2001,Z2001⟩,Z3048,Z4722⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5281 u56 56) u79 79) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1394,Z6428,Z1394,Z1394⟩,(R u45 Z2386 45),Z3456⟩,⟨⟨Z455,Z5478,Z455,Z455⟩,⟨(R u29 Z1509 29),(R (R Z6648 u44 44) u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2615 113),Z3761⟩,⟨⟨(R Z959 u20 20),(R (R (R Z5792 u56 56) u103 103) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1837,Z7122,Z1837,Z1837⟩,Z2952,(R (R Z4356 u56 56) u120 120)⟩,⟨⟨Z1148,(R (R Z6076 u44 44) u108 108),Z1148,Z1148⟩,⟨(R u109 Z2115 109),(R (R Z7616 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3082,(R (R Z5082 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R (R Z5309 u56 56) u79 79) u120 120),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),Z6478,(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,(R u113 Z2509 113),Z3506⟩,⟨⟨(R u76 Z546 76),Z5525,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6766,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,Z2674,Z3830⟩,⟨⟨Z1018,(R (R (R Z5834 u56 56) u103 103) u120 120),Z1018,Z1018⟩,⟨Z1871,Z7320,Z1871,Z1871⟩,Z2990,Z4466⟩,⟨⟨Z1198,Z6134,Z1198,Z1198⟩,⟨(R Z2211 u44 44),(R (R Z7690 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3158,(R (R Z5152 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z1229 96),(R (R Z6144 u44 44) u108 108),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2236 u108 108),Z7733,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3202⟩,⟨⟨(R Z190 u72 72),(R (R Z5332 u20 20) u103 103),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1441,Z6500,Z1441,Z1441⟩,(R u113 Z2514 113),Z3538⟩,⟨⟨(R u76 Z593 76),Z5531,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z6840,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,(R Z2680 u120 120),Z3866⟩,⟨⟨Z1023,(R (R Z5849 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1924,Z7334,Z1924,Z1924⟩,Z2996,(R (R Z4500 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5196 u20 20) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1322,Z6248,Z1322,Z1322⟩,⟨(R u109 Z2316 109),(R (R Z7824 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3276 64)⟩,⟨⟨Z300,(R Z5387 u20 20),Z300,Z300⟩,⟨(R u96 (R u76 Z1458 76) 96),Z6556,(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,(R u113 Z2550 113),Z3633⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5577 u56 56) u112 112) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1736,Z6966,Z1736,Z1736⟩,Z2779,(R (R Z4190 u20 20) u79 79)⟩,⟨⟨Z1042,Z5956,Z1042,Z1042⟩,⟨Z1971,Z7501,Z1971,Z1971⟩,Z3032,(R (R (R Z4696 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5220 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1367,Z6386,Z1367,Z1367⟩,(R u45 Z2334 45),Z3357⟩,⟨⟨(R u8 Z359 8),Z5424,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u93 Z1492 93),Z6614,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2588 49),Z3707⟩,⟨⟨Z922,(R (R (R Z5698 u56 56) u112 112) u120 120),Z922,Z922⟩,⟨(R Z1817 u103 103),Z7062,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z2837 u103 103) u120 120),(R (R (R Z4300 u20 20) u56 56) u120 120)⟩,⟨⟨Z1116,Z6036,Z1116,Z1116⟩,⟨(R u8 Z2037 8),Z7569,(R u8 Z2037 8),(R u8 Z2037 8)⟩,(R u64 Z3053 64),(R (R Z5059 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5290 u79 79) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1403,Z6444,Z1403,Z1403⟩,(R u109 Z2420 109),Z3464⟩,⟨⟨(R u76 Z489 76),(R Z5502 u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1531 93),Z6676,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2642,Z3794⟩,⟨⟨Z970,(R (R Z5803 u56 56) u120 120),Z970,Z970⟩,⟨Z1854,Z7147,Z1854,Z1854⟩,Z2975,Z4374⟩,⟨⟨Z1169,Z6096,Z1169,Z1169⟩,⟨Z2156,Z7641,Z2156,Z2156⟩,(R Z3102 u108 108),(R (R (R Z5098 u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5171 u78 78) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1254,Z6160,Z1254,Z1254⟩,⟨(R Z2240 u108 108),(R (R Z7748 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u8 Z261 8),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u96 (R u76 Z1445 76) 96),Z6520,(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,(R u113 Z2518 113),Z3566⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5555 u56 56) u120 120),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R (R Z6856 u44 44) u108 108),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,(R u113 Z2708 113),Z3881⟩,⟨⟨Z1027,(R (R Z5858 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1937,Z7341,Z1937,Z1937⟩,Z3005,Z4510⟩⟩,⟨⟨⟨Z35,(R (R (R Z5203 u20 20) u79 79) u112 112),Z35,Z35⟩,⟨Z1343,Z6264,Z1343,Z1343⟩,(R u109 Z2321 109),Z3320⟩,⟨⟨(R u8 Z310 8),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u29 Z1474 29),Z6572,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2554 113),Z3641⟩,⟨⟨(R Z748 u16 16),Z5586,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1756,Z6979,Z1756,Z1756⟩,(R Z2783 u120 120),(R Z4206 u79 79)⟩,⟨⟨(R u93 Z1077 93),Z5980,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1983,(R (R Z7515 u44 44) u108 108),Z1983,Z1983⟩,Z3037,(R (R Z4709 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5230 u79 79) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1374,Z6410,Z1374,Z1374⟩,(R u109 Z2360 109),Z3399⟩,⟨⟨(R u8 Z366 8),Z5430,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1497 93),(R (R Z6630 u44 44) u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2602 113),Z3719⟩,⟨⟨Z930,Z5706,Z930,Z930⟩,⟨Z1822,Z7095,Z1822,Z1822⟩,(R u113 Z2921 113),(R Z4310 u20 20)⟩,⟨⟨Z1134,Z6052,Z1134,Z1134⟩,⟨(R u8 Z2048 8),Z7576,(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u64 Z3059 64),(R (R Z5066 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5299 u56 56) u79 79) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1408,Z6458,Z1408,Z1408⟩,(R u49 Z2492 49),Z3491⟩,⟨⟨(R Z510 u78 78),Z5507,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1564 29),Z6704,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2652 u20 20),Z3800⟩,⟨⟨Z980,(R (R Z5813 u56 56) u120 120),Z980,Z980⟩,⟨Z1863,(R (R Z7208 u44 44) u108 108),Z1863,Z1863⟩,Z2983,(R (R Z4408 u56 56) u120 120)⟩,⟨⟨Z1180,Z6118,Z1180,Z1180⟩,⟨(R Z2183 u108 108),Z7652,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u45 (R u29 Z3115 29) 45),(R Z5109 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1287 93),Z6184,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2300 45),(R (R Z7769 u44 44) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z283,(R (R (R Z5359 u20 20) u56 56) u120 120),Z283,Z283⟩,⟨(R u76 Z1449 76),Z6538,(R u76 Z1449 76),(R u76 Z1449 76)⟩,(R u49 Z2523 49),Z3582⟩,⟨⟨Z618,(R (R (R Z5562 u56 56) u103 103) u120 120),Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6903,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2734,(R (R Z4126 u20 20) u78 78)⟩,⟨⟨Z1031,(R (R (R Z5865 u56 56) u112 112) u120 120),Z1031,Z1031⟩,⟨Z1948,Z7364,Z1948,Z1948⟩,Z3018,Z4588⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5208 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1354,Z6280,Z1354,Z1354⟩,(R u109 Z2325 109),Z3331⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z5405 u20 20),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1484 93),Z6584,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2558 113),Z3647⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5639 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1763,(R (R Z7019 u44 44) u108 108),Z1763,Z1763⟩,(R Z2808 u56 56),(R Z4250 u79 79)⟩,⟨⟨Z1095,(R (R Z6002 u44 44) u108 108),Z1095,Z1095⟩,⟨Z1994,(R (R Z7539 u44 44) u108 108),Z1994,Z1994⟩,Z3044,(R (R Z4716 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5243 u56 56) u79 79) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1386,Z6418,Z1386,Z1386⟩,(R u45 Z2383 45),Z3452⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5472,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z6640 u44 44) u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2612 113),Z3756⟩,⟨⟨Z934,(R (R Z5785 u56 56) u120 120),Z934,Z934⟩,⟨Z1830,(R (R Z7111 u44 44) u108 108),Z1830,Z1830⟩,Z2942,Z4342⟩,⟨⟨Z1143,Z6068,Z1143,Z1143⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R Z7605 u44 44) u108 108),(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,Z3067,(R (R Z5072 u78 78) u79 79)⟩⟩,⟨⟨⟨Z141,(R (R Z5306 u79 79) u112 112),Z141,Z141⟩,⟨Z1412,(R (R Z6466 u44 44) u108 108),Z1412,Z1412⟩,(R u113 Z2506 113),Z3500⟩,⟨⟨(R Z536 u12 12),Z5522,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1568 29),Z6736,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2663,Z3818⟩,⟨⟨Z988,(R (R (R (R Z5828 u56 56) u103 103) u112 112) u120 120),Z988,Z988⟩,⟨(R Z1868 u108 108),Z7311,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2987,Z4422⟩,⟨⟨Z1193,Z6128,Z1193,Z1193⟩,⟨(R Z2188 u108 108),(R (R Z7667 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u109 (R u93 Z3147 93) 109),(R (R (R Z5134 u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1307,(R (R Z6208 u44 44) u108 108),Z1307,Z1307⟩,⟨(R u45 Z2312 45),(R (R Z7798 u44 44) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3263⟩,⟨⟨(R Z296 u72 72),(R (R Z5374 u20 20) u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u76 Z1453 76),Z6546,(R u76 Z1453 76),(R u76 Z1453 76)⟩,(R u49 Z2528 49),Z3595⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5573 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1723,Z6948,Z1723,Z1723⟩,Z2769,(R Z4142 u78 78)⟩,⟨⟨Z1037,Z5883,Z1037,Z1037⟩,⟨Z1966,(R (R Z7370 u44 44) u108 108),Z1966,Z1966⟩,Z3028,(R (R (R Z4636 u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5214 u79 79) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1359,Z6362,Z1359,Z1359⟩,(R u45 Z2330 45),Z3341⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R Z5414 u20 20) u56 56) u120 120),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1488 93),Z6596,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2578 49),Z3675⟩,⟨⟨(R Z906 u20 20),(R (R Z5649 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1789,Z7056,Z1789,Z1789⟩,Z2831,(R Z4276 u20 20)⟩,⟨⟨Z1107,Z6020,Z1107,Z1107⟩,⟨Z2002,(R (R Z7549 u44 44) u108 108),Z2002,Z2002⟩,Z3049,Z4726⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5284 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1395,Z6432,Z1395,Z1395⟩,(R u45 Z2393 45),Z3458⟩,⟨⟨Z459,(R (R (R Z5484 u56 56) u103 103) u120 120),Z459,Z459⟩,⟨(R u29 Z1510 29),Z6656,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2616 113),Z3763⟩,⟨⟨(R Z960 u20 20),(R Z5795 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1845,(R (R Z7130 u44 44) u108 108),Z1845,Z1845⟩,Z2958,Z4358⟩,⟨⟨Z1154,Z6080,Z1154,Z1154⟩,⟨(R u109 Z2116 109),Z7633,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3087,(R (R (R Z5083 u20 20) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z5312 u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1437 u12 12) u20 20),Z6484,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,(R u113 Z2510 113),Z3527⟩,⟨⟨(R u76 Z547 76),Z5526,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6770,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,(R Z2675 u120 120),Z3850⟩,⟨⟨Z1019,(R (R Z5839 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u45 Z1873 45),Z7323,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2991,Z4476⟩,⟨⟨Z1200,Z6136,Z1200,Z1200⟩,⟨(R Z2212 u44 44),(R (R Z7698 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u64 Z3169 64),(R (R (R Z5153 u56 56) u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5162 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 Z1232 96),Z6148,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2237 u108 108),(R (R Z7734 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u65 Z221 65),(R (R Z5335 u20 20) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u76 Z1442 76),(R (R Z6506 u44 44) u108 108),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u113 Z2515 113),Z3540⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5545,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z6841 u44 44) u108 108),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,Z2681,Z3868⟩,⟨⟨Z1024,(R (R (R Z5853 u56 56) u112 112) u120 120),Z1024,Z1024⟩,⟨Z1925,Z7335,Z1925,Z1925⟩,Z2997,Z4502⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5199 u20 20) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1323,Z6252,Z1323,Z1323⟩,⟨(R u109 Z2317 109),(R (R Z7825 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩,⟨⟨(R u8 Z302 8),(R Z5388 u20 20),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u76 Z1459 76),Z6560,(R u76 Z1459 76),(R u76 Z1459 76)⟩,(R u113 Z2551 113),Z3635⟩,⟨⟨(R Z745 u16 16),(R (R Z5581 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1749,Z6971,Z1749,Z1749⟩,Z2780,(R Z4194 u79 79)⟩,⟨⟨(R u29 Z1044 29),Z5958,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1972,(R (R Z7505 u44 44) u108 108),Z1972,Z1972⟩,Z3033,(R Z4698 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5221 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1368,Z6402,Z1368,Z1368⟩,(R u45 Z2336 45),Z3359⟩,⟨⟨(R u8 Z360 8),Z5425,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1493 93),Z6616,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2589 49),Z3710⟩,⟨⟨Z923,(R (R Z5702 u56 56) u120 120),Z923,Z923⟩,⟨Z1818,Z7064,Z1818,Z1818⟩,(R (R Z2838 u103 103) u120 120),(R Z4302 u20 20)⟩,⟨⟨Z1119,Z6040,Z1119,Z1119⟩,⟨(R u8 Z2039 8),Z7570,(R u8 Z2039 8),(R u8 Z2039 8)⟩,Z3054,(R (R Z5063 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5291 u79 79) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1404,Z6452,Z1404,Z1404⟩,(R (R Z2457 u16 16) u44 44),Z3465⟩,⟨⟨(R u76 Z499 76),(R (R Z5503 u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1533 93),Z6680,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R Z2649 u56 56),Z3795⟩,⟨⟨Z971,(R (R (R Z5807 u56 56) u112 112) u120 120),Z971,Z971⟩,⟨Z1856,Z7149,Z1856,Z1856⟩,Z2976,Z4394⟩,⟨⟨Z1172,Z6102,Z1172,Z1172⟩,⟨(R Z2158 u44 44),Z7643,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R (R Z3103 u108 108) u128 128),(R Z5099 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5173 u78 78) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1255 29),Z6164,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2241,(R (R Z7749 u44 44) u108 108),Z2241,Z2241⟩,Z3209⟩,⟨⟨(R u8 Z262 8),(R (R Z5355 u20 20) u103 103),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u96 Z1446 96),Z6528,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u113 Z2519 113),Z3572⟩,⟨⟨(R u76 Z605 76),Z5558,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6857,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R u113 Z2714 113),Z3887⟩,⟨⟨Z1028,(R (R Z5859 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1940,Z7344,Z1940,Z1940⟩,Z3006,Z4512⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5204 u20 20) u56 56) u79 79) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1347,(R (R Z6266 u44 44) u108 108),Z1347,Z1347⟩,(R u109 Z2322 109),Z3324⟩,⟨⟨Z314,(R Z5400 u20 20),Z314,Z314⟩,⟨(R u29 Z1475 29),(R (R Z6574 u44 44) u108 108),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2555 113),Z3642⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5594 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1759,Z6987,Z1759,Z1759⟩,Z2785,(R (R Z4234 u79 79) u112 112)⟩,⟨⟨(R u93 Z1082 93),Z5992,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1984,Z7517,Z1984,Z1984⟩,Z3038,(R (R Z4710 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5231 u56 56) u79 79) u120 120),Z88,Z88⟩,⟨Z1380,Z6412,Z1380,Z1380⟩,(R u109 Z2361 109),Z3417⟩,⟨⟨(R u8 Z369 8),(R (R Z5439 u56 56) u120 120),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u93 Z1498 93),(R (R Z6632 u44 44) u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2603 113),Z3733⟩,⟨⟨Z931,(R (R (R Z5764 u56 56) u103 103) u120 120),Z931,Z931⟩,⟨Z1824,(R (R Z7100 u44 44) u108 108),Z1824,Z1824⟩,(R u113 Z2928 113),Z4314⟩,⟨⟨Z1137,Z6058,Z1137,Z1137⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z7581 u44 44) u108 108),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3061,(R (R Z5067 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5301 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1409,Z6460,Z1409,Z1409⟩,(R u49 Z2493 49),Z3495⟩,⟨⟨Z512,Z5508,Z512,Z512⟩,⟨(R u29 Z1565 29),Z6713,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2653 u20 20) u56 56),Z3811⟩,⟨⟨Z983,(R (R (R Z5819 u56 56) u103 103) u120 120),Z983,Z983⟩,⟨(R Z1865 u108 108),Z7230,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2984,Z4410⟩,⟨⟨Z1181,Z6120,Z1181,Z1181⟩,⟨(R Z2184 u108 108),(R (R Z7653 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u45 (R u29 Z3121 29) 45),(R (R (R Z5111 u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5183 u56 56) u78 78) u112 112) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1292 93),Z6186,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2302 45),Z7770,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3259 u128 128)⟩,⟨⟨Z292,(R Z5360 u20 20),Z292,Z292⟩,⟨(R u96 Z1450 96),Z6540,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u49 Z2524 49),Z3585⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5563 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6905,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2755 u56 56),(R Z4130 u78 78)⟩,⟨⟨Z1034,(R (R Z5869 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1950,Z7365,Z1950,Z1950⟩,Z3023,Z4593⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5209 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1355,Z6288,Z1355,Z1355⟩,(R u109 Z2326 109),Z3333⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R (R Z5408 u20 20) u56 56) u112 112) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1485 93),Z6586,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2575,Z3649⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5643 u56 56) u112 112) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,Z7041,Z1765,Z1765⟩,(R Z2809 u56 56),(R Z4254 u20 20)⟩,⟨⟨Z1096,(R (R Z6004 u44 44) u108 108),Z1096,Z1096⟩,⟨Z1996,(R (R Z7546 u44 44) u108 108),Z1996,Z1996⟩,Z3046,(R (R Z4718 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5254 u56 56) u79 79) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1388,Z6420,Z1388,Z1388⟩,(R u45 Z2384 45),Z3454⟩,⟨⟨(R u1 Z408 1),Z5474,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1507 29),(R (R Z6641 u44 44) u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2613 113),Z3758⟩,⟨⟨Z936,Z5786,Z936,Z936⟩,⟨Z1831,Z7120,Z1831,Z1831⟩,Z2946,(R Z4350 u112 112)⟩,⟨⟨Z1145,Z6070,Z1145,Z1145⟩,⟨(R u45 Z2084 45),(R (R Z7612 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u64 Z3070 64),(R (R Z5078 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R (R Z5307 u56 56) u79 79) u120 120),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1413,(R (R Z6468 u44 44) u108 108),Z1413,Z1413⟩,(R u113 Z2507 113),Z3503⟩,⟨⟨(R u76 Z541 76),Z5523,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1569 29),Z6740,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2668,Z3821⟩,⟨⟨Z1016,(R (R (R Z5832 u56 56) u103 103) u120 120),Z1016,Z1016⟩,⟨(R Z1869 u108 108),(R (R Z7313 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2988,(R (R Z4456 u56 56) u120 120)⟩,⟨⟨Z1195,Z6130,Z1195,Z1195⟩,⟨Z2189,(R (R Z7669 u44 44) u108 108),Z2189,Z2189⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z5149 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1310,Z6228,Z1310,Z1310⟩,⟨(R u109 Z2313 109),(R (R Z7799 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3265 64)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R (R Z5378 u20 20) u56 56) u120 120),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u76 Z1455 76),Z6548,(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R u49 Z2530 49),Z3613⟩,⟨⟨(R Z692 u16 16),Z5574,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1727,(R (R Z6952 u44 44) u108 108),Z1727,Z1727⟩,Z2770,(R (R (R Z4174 u56 56) u78 78) u120 120)⟩,⟨⟨Z1039,Z5907,Z1039,Z1039⟩,⟨Z1967,(R (R Z7377 u44 44) u108 108),Z1967,Z1967⟩,Z3029,(R (R Z4678 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5215 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1360,Z6366,Z1360,Z1360⟩,(R u45 Z2331 45),Z3351⟩,⟨⟨(R u8 Z354 8),(R Z5415 u20 20),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1489 93),(R (R Z6602 u44 44) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2579 49),Z3680⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5683 u56 56) u103 103) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1800,Z7057,Z1800,Z1800⟩,(R (R Z2834 u103 103) u120 120),(R Z4278 u20 20)⟩,⟨⟨Z1108,Z6024,Z1108,Z1108⟩,⟨Z2030,(R (R Z7550 u44 44) u108 108),Z2030,Z2030⟩,Z3050,Z4730⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5286 u79 79) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1396,Z6434,Z1396,Z1396⟩,(R u45 Z2395 45),Z3460⟩,⟨⟨Z478,(R (R Z5490 u56 56) u120 120),Z478,Z478⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6660,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,(R u113 Z2617 113),Z3765⟩,⟨⟨Z962,(R Z5797 u112 112),Z962,Z962⟩,⟨Z1848,(R (R Z7138 u44 44) u108 108),Z1848,Z1848⟩,Z2962,Z4362⟩,⟨⟨Z1155,Z6088,Z1155,Z1155⟩,⟨(R u109 Z2121 109),Z7635,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z3099 u108 108) u128 128),(R (R (R (R Z5084 u20 20) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u32 32),Z6486,(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z1438 u12 12) u20 20) u32 32)⟩,(R u113 Z2511 113),Z3528⟩,⟨⟨(R u76 Z548 76),(R (R Z5528 u56 56) u120 120),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1590 93),Z6809,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2676 u120 120),Z3854⟩,⟨⟨Z1020,(R (R (R Z5843 u56 56) u112 112) u120 120),Z1020,Z1020⟩,⟨(R u45 Z1885 45),(R (R Z7325 u44 44) u108 108),(R u45 Z1885 45),(R u45 Z1885 45)⟩,Z2993,Z4492⟩,⟨⟨Z1201,Z6138,Z1201,Z1201⟩,⟨Z2215,(R (R Z7705 u44 44) u108 108),Z2215,Z2215⟩,(R u64 Z3173 64),(R Z5155 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18163 ok18163)
